import Pipeline.Surface.Tr.FragmentReceiverConjunction

/-! # Experimental F0019 / #248, require sequences and action locals -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverConjunction
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open CompareGuards (view atFuel)
open Scope (Seen)
open LocalGuards (Recorded)
open Syntax (Suffix SuffixAt Inside)

variable {s : Schema} {h : Header} {e : SExpr} {w f : Writes} {n k : Nat}
  {p q sp outer : Span} {ss : List SStmt}
  {g : Graph} {m : String} {src : Source} {file : SourceFile}

/-- Below a conjunction, a scoped leaf charges its full statement height
to the inferred nodes. A grouped leaf already carries a bound of 16.
A binding charges the suffix to its scan and lowers depth for the
initializer. Each conjunction also consumes one level of depth. -/
theorem GuardTree.height (tree : GuardTree e w f n) {d env method want t}
    (typed : expr s method d env false want e = some t) :
    n ≤ max (16 + d) t.size.nodes := by
  induction tree generalizing d want t with
  | localFormula leaf => exact Nat.le_trans (leaf.nodes typed) (Nat.le_max_right _ _)
  | grouped _ small => omega
  | conj _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of typed
      have a := il l
      have b := ir r
      simp [size,node]
      omega

  | @binding b ann _ _ _ _ _ _ _ _ _ _ tail ih =>
    obtain ⟨_,_,rfl,scan,_,size⟩ := Nested.inner_input_at typed
    obtain ⟨_,_,val,rest⟩ := Annotated.scan_step b scan
    have left := ih val
    have right := (suffix_chain tail).size rest
    cases ann <;> simp [node,leaf] at right <;> omega

/-- Source syntax only. Index by the exact reverse write schedule and
sufficient fuel. The condition costs two calls before tr, the suffix one.
Both branches receive the same remainder of the enclosing trBlockA. -/
inductive Sequence (sp : Span) : List SStmt → Writes → Nat → Prop where
  | done : Sequence sp [] ⟨[(sp,.state)],[]⟩ 4
  | guard {c q u flat n tail v b} (head : GuardTree c u flat n)
      (rest : Sequence sp tail v b) :
      Sequence sp (.require c q :: tail) (u.thenWrite v) (max (3*n+2) (b+1))

/-- Charge only the independent source size of each require. The fallback
is unreachable once the independent scan has supplied each inference. -/
def charge (s : Schema) (h : Header) : List SStmt → Nat
  | .require c _ :: tail =>
    1 + ((infer s (view h) 16 false (some .bool) c).map (·.size.nodes)).getD 0 + charge s h tail
  | _ => 0

def Inputs (s : Schema) (h : Header) (ss : List SStmt) :=
  ∀ c q, (.require c q : SStmt) ∈ ss → Signature s (view h) ∧
    ∃ v, infer s (view h) 16 false (some .bool) c = some v

theorem Sequence.derive (seq : Sequence sp ss w k) (v : Valid g m src) (hf : g.files = [file])
    (mem : h ∈ file.ast.items.flatMap headers)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    h.2.selfParam.isSome = true ∧ charge src.layout h ss ≤ 256 ∧ Inputs src.layout h ss := by
  refine CompareGuards.scan ((header_ranges v.2.1 hf).1 h mem)
    ((signature_inputs v hf).typed h mem) (body_inputs v hf h mem)
    (Sequential.budgets v hf h mem) shape (fun xs => ∃ u b, Sequence sp xs u b)
    (Inputs src.layout h) (charge src.layout h) ⟨_,_,seq⟩ rfl (by simp [Inputs]) ?_ ?_
  · rintro _ _ ⟨_,_,seq⟩
    cases seq with
    | guard _ tail => exact ⟨_,_,rfl,_,_,tail⟩
  · intro c q tail t _ sig val rest
    refine ⟨by simp [charge,val],?_⟩
    intro e p hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq
      exact ⟨sig,t,val⟩
    · exact rest e p later

/-- Use the same scan for the checker height limit and the translator
budget. Short guards need at most 98 plus the prefix length. Taller ones
charge three calls per node. Both fit the actual entry fuel of 1000. -/
theorem Sequence.bound (seq : Sequence sp ss w k) (inputs : Inputs s h ss) :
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
theorem Sequence.visit (seq : Sequence sp ss w k) (inputs : Inputs s h ss)
    (small : charge s h ss ≤ 256) (placed : Syntax.Placed h.2)
    (loc : Suffix p ss (.mk .selfValue sp)) (has : h.2.selfParam.isSome = true) :
    Fits p w ∧
    (∀ {st id outer}, Ready s h id st w.types → PlainScope st →
      (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st w.types w.names)) ∧
    (∀ {last id fuel}, PlainScope last → NamedLt.Plain last → Scalar s id last →
      (∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none) →
      Seen id (NamedLt.bound h last) w → k ≤ fuel → ∃ t, atFuel h last ss sp fuel = .ok t) := by
  induction seq generalizing p with
  | done =>
    have base : Annotated.Plan sp [] ⟨[(sp,.state)],[]⟩ := .done
    exact ⟨base.range (s := s) (h := h) loc,
      fun slots scope => base.run loc scope has slots (by decide),
      fun scope plain scalar safe seen room => base.render loc scope has plain scalar safe seen room⟩
  | @guard c q u _ _ tail v _ tree _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    obtain ⟨sig,t,val⟩ := inputs _ q (.head _)
    have input : Input s (view h) _ := ⟨placed.guardSignature,sig,rfl,16,false,some .bool,t,val⟩
    have len := tree.height val
    simp only [charge,val,Option.map_some,Option.getD_some] at small
    obtain ⟨fit,run,render⟩ := ih (fun e p hit => inputs e p (.tail _ hit)) (by omega) later
    refine ⟨(tree.ranges here).1.concat fit here.span sub sep,?_,?_⟩
    · intro st id outer slots scope
      have fresh : Ready s h id st (v.types ++ u.types) := slots
      unfold Check.stepBlock at run ⊢
      rw [tree.consume input (by omega) scope here fresh.append.1 has,
        run (st := write id (headerKey h) st u.types u.names)
          ((fresh.locals u.names).append.2) (Annotated.scope_write scope _ _ _ _)]
      simp only [Writes.thenWrite,write_append]
    · intro last id fuel scope plain scalar safe seen room
      obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
      obtain ⟨x,guardTerm⟩ := tree.render input scope here has plain scalar safe
        (.inl seen.seq.1) d (by omega)
      obtain ⟨y,suffix⟩ := render scope plain scalar (fun q i => safe q (sub.trans i))
        seen.seq.2 (fuel := d+1) (by omega)
      refine ⟨(Alg.act .empty .int).req x y,?_⟩
      unfold atFuel at suffix ⊢
      rw [trBlockA.eq_def]
      simp only [BoolTree.atBool guardTerm,suffix]
      rfl

open Variant Inventory TypedChain

/-- The callable loop and final selection are independent of the action
grammar. Both callers below derive the visits from their syntax. -/
private theorem finish_action {b}
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (act : h.2.kind = .action)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h)
    (has : h.2.selfParam.isSome = true) (active : ¬ Guarded.Prior h) (bound : b ≤ 770)
    (visit : ∀ {p}, Suffix p ss (.mk .selfValue sp) → Fits p w ∧
      (∀ {st id outer}, Ready src.layout h id st w.types → PlainScope st →
        (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
          .ok ((),write id (headerKey h) st w.types w.names)) ∧
      (∀ {last id fuel}, PlainScope last → NamedLt.Plain last → Scalar src.layout id last →
        (∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none) →
        Seen id (NamedLt.bound h last) w → b ≤ fuel → ∃ t, atFuel h last ss sp fuel = .ok t)) :
    ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      Recorded src.layout h w last ∧
      (∀ k, b ≤ k → ∃ u, atFuel h last ss sp k = .ok u) ∧
      stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true =
        atFuel h last ss sp 1000 := by
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply CompareGuards.fields_of v
    intro file' eq j hj
    have same := List.singleton_inj.mp (eq.symm.trans hf)
    subst file'
    rcases others j hj with old | eq
    · exact .inl old
    · exact .inr (eq.symm ▸ has)
  obtain ⟨label,layout⟩ := fields
  let post := fun j last => (Guarded.Prior j → Branch.MixedPost src.layout j last) ∧
    (j = h → Recorded src.layout h w last)
  have steps : ∀ {file'}, g.files = [file'] → ∀ j ∈ file'.ast.items.flatMap headers,
      Advance src.layout j (fun i t => After j (post j) i t ∧
        (¬ (Scoped.Shape j ∨ ¬ Branch.Prior j) → Saved src.layout i j t)) := by
    intro file' eq j hj id st hs ready scalar basis ds
    have same := List.singleton_inj.mp (eq.symm.trans hf)
    subst file'
    rcases others j hj with old | same
    · obtain ⟨mid,loop,tail,mode,units,keep,tables,read,saved⟩ :=
        ReceiverGuards.advance v hf layout hj (.inl old) ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
        ⟨(read last body unchanged).1,fun eq => (active (eq ▸ old)).elim⟩),saved⟩
    · subst j
      have next : Advance src.layout h (After h (Recorded src.layout h w)) :=
        LocalGuards.advanceScoped has act shape (fun loc => (visit loc).1)
          (fun loc slots scope => (visit loc).2.1 slots scope)
      obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ := next ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
        ⟨fun old => (active old).elim,fun _ => read last body unchanged⟩),
        fun miss => (miss (.inr (fun prior => active (.inl (.inl prior))))).elim⟩
  obtain ⟨file',_,_,_,_,_,id,_,_,last,r,tables,scope,scalar,unit,read⟩ :=
    produced_scoped (test := fun j => Scoped.Shape j ∨ ¬ Branch.Prior j)
      (reads := post) v layout steps
  have same := List.singleton_inj.mp (r.prepared.file.symm.trans hf)
  subst file'
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  have recorded := (read h mem).1.2 rfl
  have run : ∀ k, b ≤ k → ∃ u, atFuel h last ss sp k = .ok u := by
    obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
    cases name.symm.trans owner
    obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
    intro k room
    exact (visit loc).2.2 scope r.plain scalar
      (fun q i => written_no_bv range.1 ready body r.plain scalar (sub.trans i)) seen room
  have entry := CompareGuards.entry shape r.plain
  have all : Translations file id last := by
    intro j hj
    rcases others j hj with old | same
    · exact old.translated ((signature_inputs v hf).typed j hj) r.plain
        ((read j hj).1.1 old) (read j hj).2
    · subst j
      constructor
      · intro next a
        obtain rfl := a.receiver has
        obtain ⟨x,ok⟩ := run 1000 (by omega)
        exact ⟨x,entry.trans ok⟩
      · intro fn
        cases fn.symm.trans act
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr (r.selected_terms scalar unit all)
  have state : t.model.S = .int := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := retained
    have slot := (r.lower.result.full_layout full names).1
    exact (Prod.mk.inj (Except.ok.inj (slot.symm.trans (r.state_of scalar)))).2
  exact ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,state,recorded,run,entry⟩

/-- A nonempty require sequence in one action. The syntax index gives
the exact marks and a sufficient budget. Validity supplies the aggregate
height bound and the guard inputs. GuardTree retains its leaf bounds. -/
theorem Sequence.complete {b} (seq : Sequence sp (.require e q :: ss) w b)
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (act : h.2.kind = .action)
    (shape : h.2.body = .mk (.require e q :: ss) (.mk .selfValue sp) outer)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h) :
    b ≤ 770 ∧ ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      Recorded src.layout h w last ∧
      (∀ k, b ≤ k → ∃ u, atFuel h last (.require e q :: ss) sp k = .ok u) ∧
      stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true =
        atFuel h last (.require e q :: ss) sp 1000 := by
  have active := Guarded.outside act shape
  obtain ⟨has,small,inputs⟩ := seq.derive v hf mem shape
  have placed := (header_ranges v.2.1 hf).1 h mem
  have bound := seq.bound inputs
  have room : b ≤ 770 := by omega
  exact ⟨room,finish_action v hf mem act shape others has active room
    (fun loc => seq.visit inputs small placed loc has)⟩

end Pipeline.Surface.Tr.Fragment.ReceiverConjunction

namespace Pipeline.Surface.Tr.Fragment.Witness.GuardSequence
open _root_.Surface LocalTail
open Fragment.ReceiverConjunction (GuardTree Sequence)
open Witness.ReceiverConjunction (test localBlock testMarks blockMarks testTree localTree)
open Compare (graphWith fileWith stepWith)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

/-- Both guards declare their own x. The receiver changes operand order
between guards. Moving a literal before the pair costs one suffix call. -/
def first : SExpr :=
  .mk (.binary .and (localBlock 115) (test 135 false "n")) ⟨115,146⟩

def second (name := "n") : SExpr :=
  .mk (.binary .and (test 147 true name) (localBlock 159)) ⟨147,178⟩

def guards (late : Bool) (name := "n") : List SStmt :=
  let a := _root_.Surface.Stmt.require first ⟨114,146⟩
  let b := _root_.Surface.Stmt.require (second name) ⟨146,179⟩
  if late then [.require (.mk (.bool true) ⟨113,114⟩) ⟨112,114⟩,a,b]
  else [a,b,.require (.mk (.bool true) ⟨179,180⟩) ⟨179,180⟩]

def graph (late : Bool) := graphWith (guards late)

def marks (late : Bool) : Writes :=
  let a := ((blockMarks 115).thenWrite (testMarks 135 false)).mark ⟨115,146⟩ .flag
  let b := ((testMarks 147 true).thenWrite (blockMarks 159)).mark ⟨147,178⟩ .flag
  let tail : Writes := ⟨[(⟨180,184⟩,.state)],[]⟩
  let lit : Writes := ⟨[(if late then ⟨113,114⟩ else ⟨179,180⟩,.flag)],[]⟩
  if late then lit.thenWrite (a.thenWrite (b.thenWrite tail))
  else a.thenWrite (b.thenWrite (lit.thenWrite tail))

def budget (late : Bool) := if late then 16 else 15

theorem sequence (late : Bool) (name : String) :
    Sequence ⟨180,184⟩ (guards late name) (marks late) (budget late) := by
  have a := GuardTree.conj ⟨115,146⟩ (localTree 115) (testTree 135 false "n")
  have b := GuardTree.conj ⟨147,178⟩ (testTree 147 true name) (localTree 159)
  cases late
  · exact .guard a (.guard b (.guard (.grouped (.lit true ⟨179,180⟩) (by decide)) .done))
  · exact .guard (.grouped (.lit true ⟨113,114⟩) (by decide)) (.guard a (.guard b .done))

theorem valid (late : Bool) :
    ∃ src, Valid (graph late) "demo" src ∧ src.size = ⟨74,10⟩ := by
  suffices h : (bounded (graph late) "demo").map Source.size = some ⟨74,10⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases late <;> decide +kernel

theorem outside (late : Bool) : ¬ ReceiverGuards.Coverage (graph late) := by
  intro cov
  have shape : (stepWith (guards late)).2.body =
      .mk (guards late) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards late)) := by
    cases late <;> exact Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards late)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  have mem : (.require first ⟨114,146⟩ : SStmt) ∈ guards late := by
    cases late
    · exact .head _
    · exact .tail _ (.head _)
  obtain ⟨_,_,eq,run⟩ := forms _ mem
  cases eq
  have miss : (Annotated.inspectRoot first).isSome ≠ true := by decide +kernel
  obtain ⟨_,_,_,t⟩ := run.resolve_left miss
  generalize eq : ([] : LocalWrites) = paths at t
  cases t with
  | test _ cmp => cases cmp <;> contradiction
  | conj _ left _ => cases left

/-- Reusing the first block's spelling as a field in the second guard
passes the syntax derivation but fails independent resolution. -/
theorem rejected (late : Bool) :
    let ss := guards late "x"
    Sequence ⟨180,184⟩ ss (marks late) (budget late) ∧
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  refine ⟨sequence _ _,?_⟩
  cases late <;> decide +kernel

theorem other_headers (ss : List SStmt) : ∀ j ∈ (fileWith ss).ast.items.flatMap headers,
    Guarded.Prior j ∨ j = stepWith ss := by
  change ∀ j ∈ [FuelCases.item false 0,stepWith ss,
    FuelCases.item false 2,FuelCases.item false 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have prev := FuelCases.coverage false (FuelCases.file false) (.head _)
  exact ⟨.inl ((prev _ (.head _)).resolve_right (by rintro ⟨_,_,bad⟩; contradiction)),
    .inr trivial,
    .inl ((prev _ (.tail _ (.tail _ (.head _)))).resolve_right (by rintro ⟨bad,_⟩; contradiction)),
    .inl ((prev _ (.tail _ (.tail _ (.tail _ (.head _))))).resolve_right
      (by rintro ⟨bad,_⟩; contradiction)),fun _ bad => bad.elim⟩

theorem complete (late : Bool) :
    ∃ src st t, Valid (graph late) "demo" src ∧ Front.run (graph late) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph late) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧
      Recorded src.layout (stepWith (guards late)) (marks late) st ∧
      (∀ k, budget late ≤ k → ∃ u, atFuel (stepWith (guards late)) st (guards late) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith (guards late)) st (guards late) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := valid late
  have others := other_headers (guards late)
  obtain ⟨e,q,ss,eq⟩ : ∃ e q ss, guards late = .require e q :: ss := by
    cases late <;> exact ⟨_,_,_,rfl⟩
  have seq := sequence late "n"
  rw [eq] at seq
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    seq.complete (h := stepWith (guards late)) (file := fileWith (guards late))
      (outer := ⟨112,233⟩) v rfl (.tail _ (.head _)) rfl (by rw [← eq]; rfl) others
  rw [← eq] at fuel entry
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

end Pipeline.Surface.Tr.Fragment.Witness.GuardSequence

namespace Pipeline.Surface.Tr.Fragment.Witness.GuardBinding
open _root_.Surface LocalTail
open Fragment.ReceiverConjunction (GuardTree Sequence)
open Compare (graphWith fileWith stepWith)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

/-- The initializer uses its own x, before the enclosing x exists. Its
receiver test survives the inner pop. The suffix reads the new x. -/
def binder (rev : Bool) (field : String) : Sequential.Binding :=
  ⟨ident "x" 114,⟨114,115⟩,⟨114,115⟩,ReceiverConjunction.condition false rev field,⟨114,171⟩⟩

def guardExpr (rev : Bool) (field : String) (ann : Option _root_.Surface.TypeExpr) : SExpr :=
  .mk (.block (.mk [Annotated.stmt (binder rev field) ann] (ref "x" 172) ⟨113,174⟩)) ⟨113,174⟩

def guards (rev : Bool) (field := "n") (ann := some (ty "Bool" 115)) : List SStmt :=
  [.require (guardExpr rev field ann) ⟨112,175⟩,
   .require (.mk (.bool true) ⟨176,180⟩) ⟨175,180⟩]

def graph (rev : Bool) := graphWith (guards rev)

def marks (rev : Bool) : Writes :=
  let lhs := ReceiverConjunction.marks false rev
  let rhs : Writes := ⟨[(⟨172,173⟩,.flag)],[(⟨172,173⟩,"x")]⟩
  ((lhs.thenWrite rhs).mark ⟨113,174⟩ .flag).thenWrite
    ⟨[(⟨180,184⟩,.state),(⟨176,180⟩,.flag)],[]⟩

theorem sequence (rev : Bool) (field : String) {ann} (ok : Annotated.agrees .flag ann) :
    Sequence ⟨180,184⟩ (guards rev field ann) (marks rev) 20 := by
  let a : Series.Info := Sorted.flagInfo ⟨[(⟨172,173⟩,.flag)],[(⟨172,173⟩,"x")]⟩ 1
  exact .guard (.binding (binder rev field) (a := a) (ss := []) (e := ref "x" 172)
      ⟨113,174⟩ ⟨113,174⟩ ok
      (ReceiverConjunction.tree false rev field) rfl)
    (.guard (.grouped (.lit true ⟨176,180⟩) (by decide)) .done)

theorem valid (rev : Bool) :
    ∃ src, Valid (graph rev) "demo" src ∧ src.size = ⟨69,14⟩ := by
  suffices h : (bounded (graph rev) "demo").map Source.size = some ⟨69,14⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases rev <;> decide +kernel

theorem outside (rev : Bool) : ¬ ReceiverGuards.Coverage (graph rev) := by
  intro cov
  have shape : (stepWith (guards rev)).2.body =
      .mk (guards rev) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  have active : ¬ Guarded.Prior (stepWith (guards rev)) := Guarded.outside rfl shape
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards rev)) (.tail _ (.head _))).resolve_left active
  cases shape.symm.trans body
  obtain ⟨_,_,eq,run⟩ := forms _ (.head _)
  cases eq
  have miss : (Annotated.inspectRoot (guardExpr rev "n" (some (ty "Bool" 115)))).isSome ≠ true := by
    cases rev <;> decide +kernel
  obtain ⟨_,_,_,t⟩ := run.resolve_left miss
  generalize eq : ([] : LocalWrites) = paths at t
  cases t

/-- Both spellings of x are local. Neither can stand for a receiver field,
and the second binding is out of scope by the next require. -/
theorem rejected (rev : Bool) :
    let collision := guards rev "x"
    let leak : List SStmt := [.require (guardExpr rev "n" (some (ty "Bool" 115))) ⟨112,175⟩,
      .require (ref "x" 176) ⟨175,180⟩]
    Sequence ⟨180,184⟩ collision (marks rev) 20 ∧
      ∀ ss ∈ [collision,leak,guards rev "n" (some (ty "Int" 115))],
        wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro collision leak
  refine ⟨sequence _ _ rfl,?_⟩
  simp only [List.forall_mem_cons]
  cases rev <;> decide +kernel

theorem complete (rev : Bool) :
    ∃ src st t, Valid (graph rev) "demo" src ∧ Front.run (graph rev) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧
      Recorded src.layout (stepWith (guards rev)) (marks rev) st ∧
      (∀ k, 20 ≤ k → ∃ u, atFuel (stepWith (guards rev)) st (guards rev) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith (guards rev)) st (guards rev) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := valid rev
  have others := GuardSequence.other_headers (guards rev)
  have seq := sequence rev "n" (ann := some (ty "Bool" 115)) rfl
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    seq.complete (h := stepWith (guards rev)) (file := fileWith (guards rev))
      (outer := ⟨112,233⟩) v rfl (.tail _ (.head _)) rfl rfl others
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

end Pipeline.Surface.Tr.Fragment.Witness.GuardBinding

namespace Pipeline.Surface.Tr.Fragment.ActionScope
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)
open DualTail (Context empty push checkTy target)
open CompareGuards (view atFuel)
open Scope (Seen)
open Syntax (Suffix SuffixAt Inside)

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr}
  {w : Writes} {a : Series.Info} {p q sp outer : Span} {st : St} {id k : Nat}
  {cx : Cx} {Γ : TyEnv} {sc : List (String × Check.Ty × Check.Opaque)}
  {g : Graph} {m : String} {src : Source} {file : SourceFile}

/-- These initializer roots take the ordinary value route in both action
dispatchers. Nested operations are handled by the typed scanner. -/
inductive ValueRoot : SExpr → Prop where
  | flag {v sp : _} : ValueRoot (.mk (.bool v) sp)
  | number {v sp : _} : ValueRoot (.mk (.int v) sp)
  | path {p sp : _} : ValueRoot (.mk (.path p) sp)
  | unary {op v sp : _} : ValueRoot (.mk (.unary op v) sp)
  | binary {op l r sp : _} : ValueRoot (.mk (.binary op l r) sp)
  | block {b sp : _} : ValueRoot (.mk (.block b) sp)
  | projection {base f sp : _} : ValueRoot (.mk (.field (.mk .selfValue base) f) sp)

/-- Receiver comparisons add four writes and no path resolutions. -/
def fieldInfo (r : FieldLt) : Series.Info :=
  ⟨⟨r.marks,[]⟩,⟨r.marks,[]⟩,3⟩

private def receiver : SExpr → Option FieldLt
  | .mk (.binary .lt (.mk (.field (.mk .selfValue b) f) p) (.mk (.int v) q)) sp =>
    some ⟨b,f,p,v,q,sp⟩
  | _ => none

/-- Keep every previous selection. This fallback recognizes syntax only,
including misspelled fields. The independent source scan resolves them. -/
def forward : Annotated.Picker := fun ρ e =>
  match Annotated.typedPick 16 ρ e with
  | some t => some t
  | none => (receiver e).map fun r => (.flag,fieldInfo r)

/-- The checker visits the projection first in both orders. Only the
source and target comparison reverse, so the marks and cost are shared. -/
def comparisonTerm (op : _root_.Surface.BinaryOp) (rev : Bool) (r : FieldLt) : SExpr :=
  let lit := _root_.Surface.Expr.mk (.int r.value) r.rhs
  let proj := _root_.Surface.Expr.mk (.field (.mk .selfValue r.base) r.field) r.proj
  if rev then .mk (.binary op lit proj) r.root else .mk (.binary op proj lit) r.root

def fieldTerm (rev : Bool) (r : FieldLt) : SExpr := comparisonTerm .lt rev r

private theorem field_tree {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev : Bool) (r : FieldLt) :
    NumericFormula (comparisonTerm op rev r) r.marks r.marks [] 3 := by
  cases rev
  · exact .test r.root cmp (.field .receiver r.base r.field r.proj) (.lit r.value r.rhs)
  · exact .test r.root cmp (.lit r.value r.rhs) (.field .receiver r.base r.field r.proj)

private def literalFirst : SExpr → Option FieldLt
  | .mk (.binary .lt (.mk (.int v) q) (.mk (.field (.mk .selfValue b) f) p)) sp =>
    some ⟨b,f,p,v,q,sp⟩
  | _ => none

def less : Annotated.Picker := fun ρ e =>
  match forward ρ e with
  | some t => some t
  | none => (literalFirst e).map fun r => (.flag,fieldInfo r)

private theorem less_chosen {j} (hit : less ρ e = some (j,a)) :
    Annotated.typedPick 16 ρ e = some (j,a) ∨
    ∃ rev r, e = fieldTerm rev r ∧ j = .flag ∧ a = fieldInfo r := by
  unfold less forward at hit
  split at hit
  · rename_i eq
    split at eq
    · exact .inl (by rename_i ok; exact ok.trans (eq.trans hit))
    obtain ⟨r,pick,eq⟩ := Option.map_eq_some_iff.mp (eq.trans hit)
    cases eq
    refine .inr ⟨false,r,?_,rfl,rfl⟩
    unfold receiver at pick
    split at pick <;> cases pick
    rfl
  obtain ⟨r,pick,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  refine .inr ⟨true,r,?_,rfl,rfl⟩
  unfold literalFirst at pick
  split at pick <;> cases pick
  rfl

private def equality : SExpr → Option (Bool × FieldLt)
  | .mk (.binary .eq (.mk (.field (.mk .selfValue b) f) p) (.mk (.int v) q)) sp =>
    some (false,⟨b,f,p,v,q,sp⟩)
  | .mk (.binary .eq (.mk (.int v) q) (.mk (.field (.mk .selfValue b) f) p)) sp =>
    some (true,⟨b,f,p,v,q,sp⟩)
  | _ => none

def literalPick : Annotated.Picker := fun ρ e =>
  match less ρ e with
  | some t => some t
  | none => (equality e).map fun (_,r) => (.flag,fieldInfo r)

private theorem chosen {j} (hit : literalPick ρ e = some (j,a)) :
    Annotated.typedPick 16 ρ e = some (j,a) ∨
    ∃ op rev r, (op = .lt ∨ op = .eq) ∧ e = comparisonTerm op rev r ∧
      j = .flag ∧ a = fieldInfo r := by
  unfold literalPick at hit
  split at hit
  · rename_i ok
    rcases less_chosen (ok.trans hit) with old | ⟨rev,r,eq⟩
    · exact .inl old
    exact .inr ⟨.lt,rev,r,.inl rfl,eq⟩
  obtain ⟨⟨rev,r⟩,pick,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  refine .inr ⟨.eq,rev,r,.inr rfl,?_,rfl,rfl⟩
  unfold equality at pick
  split at pick <;> cases pick <;> rfl

/-- A live integer path compared with a receiver projection. Keep the
path span separate from the expression span for the resolution table. -/
structure LocalPair where
  ref : LocalRef
  base : Span
  field : Ident
  proj : Span
  root : Span
  localFirst : Bool

namespace LocalPair
variable (r : LocalPair)

def projection : SExpr := .mk (.field (.mk .selfValue r.base) r.field) r.proj

def comparison (op : _root_.Surface.BinaryOp) : SExpr :=
  if r.localFirst then .mk (.binary op r.ref.name r.projection) r.root
  else .mk (.binary op r.projection r.ref.name) r.root

def term : SExpr := r.comparison .eq

/-- A local named None can defer even on the left. Use the same context
probe as the general integer pair proof, independently of field lookup. -/
def marks : Writes :=
  let x : Writes := ⟨[(r.ref.ref,.number)],r.ref.names⟩
  let y : Writes := ⟨[(r.proj,.number),(r.base,.state)],[]⟩
  let w := if r.localFirst then visits r.ref.name r.projection x y
    else visits r.projection r.ref.name y x
  w.mark r.root .flag

def info : Series.Info := ⟨r.marks,r.marks,3⟩

private theorem test {ns : List String} {rule : Scope.Rule}
    {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (hit : r.ref.use.text ∈ ns) (use : rule.localName r.ref.use.text)
    (field : rule.projection .receiver r.projection) :
    Scope.Test ns rule (r.comparison op) r.marks 3 := by
  have x := Scope.Number.use (rule := rule) r.ref use
  have y := Scope.Number.field (rule := rule) .receiver r.base r.field r.proj field
  unfold comparison marks
  split
  · exact .compare r.root (cmp.imp_right fun eq => ⟨eq,.inl (by exact hit)⟩) x y
  · exact .compare r.root (cmp.imp_right fun eq => ⟨eq,.inr (by exact hit)⟩) y x

end LocalPair

private def localPair : SExpr → Option LocalPair
  | .mk (.binary .eq (.mk (.path ⟨[x],q⟩) t) (.mk (.field (.mk .selfValue b) f) p)) sp =>
    some ⟨⟨x,q,t⟩,b,f,p,sp,true⟩
  | .mk (.binary .eq (.mk (.field (.mk .selfValue b) f) p) (.mk (.path ⟨[x],q⟩) t)) sp =>
    some ⟨⟨x,q,t⟩,b,f,p,sp,false⟩
  | _ => none

def equalityPick : Annotated.Picker := fun ρ e =>
  match literalPick ρ e with
  | some t => some t
  | none => do
    let r ← localPair e
    guard (r.ref.use.text ∈ ρ .num)
    return (.flag,r.info)

private def lessPair : SExpr → Option LocalPair
  | .mk (.binary .lt (.mk (.path ⟨[x],q⟩) t) (.mk (.field (.mk .selfValue b) f) p)) sp =>
    some ⟨⟨x,q,t⟩,b,f,p,sp,true⟩
  | .mk (.binary .lt (.mk (.field (.mk .selfValue b) f) p) (.mk (.path ⟨[x],q⟩) t)) sp =>
    some ⟨⟨x,q,t⟩,b,f,p,sp,false⟩
  | _ => none

/-- Try the entire earlier scanner before the ordered comparison. -/
def pathPick : Annotated.Picker := fun ρ e =>
  match equalityPick ρ e with
  | some t => some t
  | none => do
    let r ← lessPair e
    guard (r.ref.use.text ∈ ρ .num)
    return (.flag,r.info)

private theorem picked {j} (hit : pathPick ρ e = some (j,a)) :
    literalPick ρ e = some (j,a) ∨
    ∃ (op : _root_.Surface.BinaryOp) (r : LocalPair), (op = .lt ∨ op = .eq) ∧
      r.ref.use.text ∈ ρ .num ∧ e = r.comparison op ∧ j = .flag ∧ a = r.info := by
  have found (p : Option LocalPair) (ok : (do
      let r ← p
      guard (r.ref.use.text ∈ ρ .num)
      return (DualTail.Kind.flag,r.info)) = some (j,a)) :
      ∃ r, p = some r ∧ r.ref.use.text ∈ ρ .num ∧ j = .flag ∧ a = r.info := by
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨r,pick,_,live,eq⟩ := ok
    cases eq
    refine ⟨r,pick,?_,rfl,rfl⟩
    by_cases mem : r.ref.use.text ∈ ρ .num
    · exact mem
    · simp [guard,mem] at live
  unfold pathPick equalityPick at hit
  split at hit
  · rename_i eq
    split at eq
    · exact .inl (by rename_i ok; exact ok.trans (eq.trans hit))
    obtain ⟨r,pick,mem,rfl,rfl⟩ := found (localPair e) (eq.trans hit)
    refine .inr ⟨.eq,r,.inr rfl,mem,?_,rfl,rfl⟩
    unfold localPair at pick
    split at pick <;> cases pick <;> rfl
  obtain ⟨r,pick,mem,rfl,rfl⟩ := found (lessPair e) hit
  refine .inr ⟨.lt,r,.inl rfl,mem,?_,rfl,rfl⟩
  unfold lessPair at pick
  split at pick <;> cases pick <;> rfl

/-- A computed left operand and a receiver on the right. The arithmetic
scanner supplies both flattened and direct marks. The pair consumes the
direct marks in the order chosen by the contextual probes. -/
structure Computed where
  lhs : SExpr
  base : Span
  field : Ident
  proj : Span
  root : Span

namespace Computed
variable (r : Computed)

def rhs : SExpr := .mk (.field (.mk .selfValue r.base) r.field) r.proj
def arithmeticTerm (op : _root_.Surface.BinaryOp) : SExpr := .mk (.binary op r.lhs r.rhs) r.root
def term : SExpr := r.arithmeticTerm .lt
def right : Series.Info := ⟨⟨[(r.proj,.number),(r.base,.state)],[]⟩,⟨[],[]⟩,2⟩
def info (u : Series.Info) := Series.test r.root r.lhs r.rhs u r.right

/-- Swap source positions before probing. The arithmetic subtree keeps
its own internal traversal and flattening policy. -/
def receiverTerm (op : _root_.Surface.BinaryOp) : SExpr := .mk (.binary op r.rhs r.lhs) r.root
def swapped : SExpr := r.receiverTerm .lt
def swappedInfo (u : Series.Info) := Series.test r.root r.rhs r.lhs r.right u

end Computed

private def computed : SExpr → Option Computed
  | .mk (.binary .lt l (.mk (.field (.mk .selfValue b) f) p)) sp => some ⟨l,b,f,p,sp⟩
  | _ => none

def sumPick : Annotated.Picker := fun ρ e =>
  match pathPick ρ e with
  | some t => some t
  | none => do
    let r ← computed e
    let u ← Annotated.arithmetic (Annotated.typedPick 16) 15 ρ r.lhs
    return (.flag,r.info u)

private def receiverFirst : SExpr → Option Computed
  | .mk (.binary .lt (.mk (.field (.mk .selfValue b) f) p) r) sp => some ⟨r,b,f,p,sp⟩
  | _ => none

def orderedPick : Annotated.Picker := fun ρ e =>
  match sumPick ρ e with
  | some t => some t
  | none => do
    let r ← receiverFirst e
    let u ← Annotated.arithmetic (Annotated.typedPick 16) 15 ρ r.lhs
    return (.flag,r.swappedInfo u)

private def receiverEqual : SExpr → Option Computed
  | .mk (.binary .eq (.mk (.field (.mk .selfValue b) f) p) r) sp => some ⟨r,b,f,p,sp⟩
  | _ => none

/-- Preserve all earlier hits. Equality uses the same operand probes as
less-than, with the operator retained for translation. -/
def receiverPick : Annotated.Picker := fun ρ e =>
  match orderedPick ρ e with
  | some t => some t
  | none => do
    let r ← receiverEqual e
    let u ← Annotated.arithmetic (Annotated.typedPick 16) 15 ρ r.lhs
    return (.flag,r.swappedInfo u)

private def computedEqual : SExpr → Option Computed
  | .mk (.binary .eq l (.mk (.field (.mk .selfValue b) f) p)) sp => some ⟨l,b,f,p,sp⟩
  | _ => none

/-- Probe arithmetic on the left of equality only after all previous routes miss.
Compute traversal from the original operands, including the receiver on the right. -/
def arithmeticPick : Annotated.Picker := fun ρ e =>
  match receiverPick ρ e with
  | some t => some t
  | none => do
    let r ← computedEqual e
    let u ← Annotated.arithmetic (Annotated.typedPick 16) 15 ρ r.lhs
    return (.flag,r.info u)

/-- Action locals are classified before the initializer. Field names are
checked later against the schema, with only self admitted as the base. -/
private def available (ns : List String) : Scope.Rule :=
  ⟨(· ∈ ns),fun ref _ => ref = .receiver⟩

/-- Plain arithmetic has no grouping probes. Keep both direct and
flattened visits, including the special first pair of an addition. -/
private def joinNumbers (op : _root_.Surface.BinaryOp) (sp : Span)
    (l r : SExpr) (u v : Series.Info) : Series.Info :=
  let height := max u.height v.height + 1
  if leftChain op l then
    let flat := u.flat.thenWrite v.marks
    ⟨flat.mark sp .number,flat,height⟩
  else
    ⟨(visits l r u.marks v.marks).mark sp .number,first op l r u.marks v.marks,height⟩

private def numbers (ns : List String) : Nat → SExpr → Option Series.Info
  | 0 => fun _ => none
  | d+1 => fun e => match e with
    | .mk (.int _) sp => some (Series.atom ⟨[(sp,.number)],[]⟩)
    | .mk (.unary .neg (.mk (.int _) p)) sp => some (Series.atom ⟨[(sp,.number),(p,.number)],[]⟩)
    | .mk (.path ⟨[x],p⟩) sp =>
      if x.text ∈ ns then some (Series.atom ⟨[(sp,.number)],[(p,x.text)]⟩) else none
    | .mk (.field (.mk .selfValue base) _) sp =>
      some ⟨⟨[(sp,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩
    | .mk (.binary .add l r) sp => do
      return joinNumbers .add sp l r (← numbers ns d l) (← numbers ns d r)
    | .mk (.binary .sub l r) sp => do
      return joinNumbers .sub sp l r (← numbers ns d l) (← numbers ns d r)
    | _ => none

private theorem numbers_sound {ns d} (ok : numbers ns d e = some a) :
    Scope.Number (available ns) e a.marks a.flat a.height := by
  induction d generalizing e a with
  | zero => contradiction
  | succ d ih =>
    rw [numbers] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    · cases ok; exact .lit _ _
    · cases ok; exact .negative _ _ _
    · rename_i x path sp
      split at ok <;> try contradiction
      cases ok
      exact .use ⟨x,path,sp⟩ (by assumption)
    · cases ok; exact .field .receiver _ _ _ rfl
    all_goals
      rename_i l r sp
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨u,left,v,right,rfl⟩ := ok
      have pair {op : _root_.Surface.BinaryOp} (arith : op = .add ∨ op = .sub) :
          let z := joinNumbers op sp l r u v
          Scope.Number (available ns) (.mk (.binary op l r) sp) z.marks z.flat z.height := by
        cases chain : leftChain op l <;> simp only [joinNumbers,chain,Bool.false_eq_true,↓reduceIte]
        · exact .pair sp arith chain (ih left) (ih right)
        · exact .more sp arith chain (ih left) (ih right)
      first | exact pair (.inl rfl) | exact pair (.inr rfl)

private theorem anchor {ns flat n} (t : Scope.Number (available ns) e w flat n) :
    Scope.Anchor ns e := by
  cases t with
  | use ref hit => exact hit
  | _ => trivial

private def comparisonOp : _root_.Surface.BinaryOp → Bool
  | .lt | .eq => true
  | _ => false

private def both : Annotated.Picker := fun ρ e =>
  match e with
  | .mk (.binary op l r) sp => do
    guard (comparisonOp op)
    let u ← numbers (ρ .num) 15 l
    let v ← numbers (ρ .num) 15 r
    let w := (visits l r u.marks v.marks).mark sp .flag
    return (.flag,⟨w,w,max u.height v.height + 1⟩)
  | _ => none

/-- Prefer every earlier schedule, including operands with nested blocks. -/
def bothPick : Annotated.Picker := fun ρ e =>
  match arithmeticPick ρ e with
  | some t => some t
  | none => both ρ e

private theorem both_sound {j} (ok : both ρ e = some (j,a)) :
    ∃ w n, j = .flag ∧ a = ⟨w,w,n⟩ ∧
      Scope.Test (ρ .num) (available (ρ .num)) e w n := by
  unfold both at ok
  split at ok <;> try contradiction
  rename_i op l r sp
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,check,u,left,v,right,eq⟩ := ok
  have cmp : op = .lt ∨ op = .eq := by
    cases op <;> simp [comparisonOp,guard] at check ⊢
  cases eq
  have lhs := numbers_sound left
  exact ⟨_,_,rfl,rfl,.compare sp (cmp.imp_right fun eq => ⟨eq,.inl (anchor lhs)⟩)
    lhs (numbers_sound right)⟩

private theorem routes {j} (ok : bothPick ρ e = some (j,a)) :
    arithmeticPick ρ e = some (j,a) ∨ ∃ w n, j = .flag ∧ a = ⟨w,w,n⟩ ∧
      Scope.Test (ρ .num) (available (ρ .num)) e w n := by
  unfold bothPick at ok
  split at ok
  · rename_i old; exact .inl (old.trans ok)
  exact .inr (both_sound ok)

/-- A local may shadow other integers. Keep the receiver available
through every initializer and suffix in a grouped operand. -/
private def keepsSelf : SStmt → Bool
  | .let_ (.mk (.path ⟨[x],_⟩) _) _ _ _ => x.text != "self"
  | _ => false

/-- The old and new walks differ only in which annotations they admit.
Both inspect the initializer before adding the new integer name. -/
private def innerWalk (pick : Series.Parse) (ρ : Context) :
    List SStmt → SExpr → Option Series.Info
  | [], e => pick ρ e
  | st :: ss, e =>
    match st with
    | .let_ (.mk (.path ⟨[x],_⟩) _) ann v _ => do
      guard (Annotated.agrees .num ann)
      let u ← pick ρ v
      let w ← innerWalk pick (push ρ x.text .num) ss e
      return Series.cons u w
    | _ => none

private abbrev Walk := Series.Parse → Context → List SStmt → SExpr → Option Series.Info

/-- Keep the field-aware arithmetic choice first. The ordinary typed
picker supplies Boolean initializers, including local reads and formulas. -/
private def mixedValue (pick : Series.Parse) : Annotated.Picker := fun ρ e =>
  match pick ρ e with
  | some a => some (.num,a)
  | none => match Annotated.typedPick 16 ρ e with
    | some (.flag,a) => some (.flag,a)
    | _ => none

private def grouped (steps : Walk) : Nat → Series.Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e => match numbers (ρ .num) (d+1) e with
    | some a => some a
    | none => match e with
      | .mk (.block (.mk ss t _)) sp => do
        guard (ss.all keepsSelf)
        return Series.enclose sp (← steps (grouped steps d) ρ ss t)
      | .mk (.binary .add l r) sp => do
        return Series.combine d .add sp l r (← grouped steps d ρ l) (← grouped steps d ρ r)
      | .mk (.binary .sub l r) sp => do
        return Series.combine d .sub sp l r (← grouped steps d ρ l) (← grouped steps d ρ r)
      | _ => none

private def groups (steps : Walk) : Annotated.Picker := fun ρ e =>
  match e with
  | .mk (.binary op l r) sp => do
    guard (comparisonOp op)
    return (.flag,Series.test sp l r (← grouped steps 15 ρ l) (← grouped steps 15 ρ r))
  | _ => none

private def selectWalk (select : Series.Parse → Annotated.Picker) : Walk := fun pick ρ ss e =>
  match Annotated.scan (select pick) ρ ss e with
  | some (.num,a) => some a
  | _ => none

private theorem selectWalk_hit {select} {pick : Series.Parse} :
    selectWalk select pick ρ ss e = some a ↔
      Annotated.scan (select pick) ρ ss e = some (.num,a) := by
  unfold selectWalk
  constructor
  · intro ok
    split at ok <;> try contradiction
    cases ok
    assumption
  · intro ok; rw [ok]

/-- Successive receiver grammars, retaining each earlier picker. -/
private inductive Forms where
  | neg | conj | equal | group

/-- Keep the full and flattened schedules separate. A conjunction visits
its left chain without the intermediate roots and its right operand in full.
Equality first tries the numeric schedule. Boolean equality visits both
children in full and keeps its own root even under conjunction. An empty
block checks its entire tail in the incoming scope and records one root. -/
private def prefixTest (forms : Forms) : Nat → Annotated.Picker
  | 0 => both
  | d+1 => fun ρ e => match forms,e with
    | _,.mk (.unary .not child) sp => do
      let result ← prefixTest forms d ρ child
      let w := result.2.marks.mark sp .flag
      return (.flag,⟨w,w,result.2.height+1⟩)
    | .neg,_ => both ρ e
    | _,.mk (.bool _) sp => some (.flag,Sorted.flagInfo ⟨[(sp,.flag)],[]⟩ 1)
    | _,.mk (.binary .and l r) sp => do
      let (_,u) ← prefixTest forms d ρ l
      let (_,v) ← prefixTest forms d ρ r
      let flat := u.flat.thenWrite v.marks
      return (.flag,⟨flat.mark sp .flag,flat,max u.height v.height + 1⟩)
    | .conj,_ => both ρ e
    | _,.mk (.binary .eq l r) sp =>
      match both ρ e with
      | some t => some t
      | none => do
        let (_,u) ← prefixTest forms d ρ l
        let (_,v) ← prefixTest forms d ρ r
        let w := (u.marks.thenWrite v.marks).mark sp .flag
        return (.flag,⟨w,w,max u.height v.height + 1⟩)
    | .group,.mk (.block (.mk [] child _)) sp => do
      let (_,u) ← prefixTest .group d ρ child
      let w := u.marks.mark sp .flag
      return (.flag,⟨w,w,u.height+1⟩)
    | _,_ => both ρ e

private theorem prefix_sound {forms d j} (hit : prefixTest forms d ρ e = some (j,a)) :
    j = .flag ∧ BoolTail.Formula (ρ .num) (available (ρ .num)) e a.marks a.flat a.height := by
  induction d generalizing forms e j a with
  | zero =>
    obtain ⟨_,_,rfl,rfl,tree⟩ := both_sound hit
    exact ⟨rfl,.test tree⟩
  | succ d ih =>
    simp only [prefixTest] at hit
    split at hit
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨_,sub,eq⟩ := hit
      cases eq
      exact ⟨rfl,.neg _ (ih sub).2⟩
    · obtain ⟨_,_,rfl,rfl,tree⟩ := both_sound hit
      exact ⟨rfl,.test tree⟩
    · cases hit
      exact ⟨rfl,.lit _ _⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨⟨_,_⟩,l,⟨_,_⟩,r,eq⟩ := hit
      cases eq
      exact ⟨rfl,.conj _ (ih l).2 (ih r).2⟩
    · obtain ⟨_,_,rfl,rfl,tree⟩ := both_sound hit
      exact ⟨rfl,.test tree⟩
    · split at hit
      · rename_i num
        obtain ⟨_,_,rfl,rfl,tree⟩ := both_sound (num.trans hit)
        exact ⟨rfl,.test tree⟩
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
        obtain ⟨⟨_,_⟩,l,⟨_,_⟩,r,eq⟩ := hit
        cases eq
        exact ⟨rfl,.equal _ (ih l).2 (ih r).2⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨⟨_,_⟩,sub,eq⟩ := hit
      cases eq
      exact ⟨rfl,.group _ _ (ih sub).2⟩
    · obtain ⟨_,_,rfl,rfl,tree⟩ := both_sound hit
      exact ⟨rfl,.test tree⟩

/-- Leave the statement evidence abstract. The scan supplies a source
walk, and independent inference turns each walk into a checked line.
The last two indices are the full height and the probe depth. A nonempty
block stops the context probe but pays for its entire statement list. -/
private abbrev Lines := List SStmt → SExpr → Series.Info → Prop

private abbrev numericScan (ρ : Context) (e : SExpr) (a : Series.Info) :=
  grouped (selectWalk mixedValue) 15 ρ e = some a

private inductive Logic (ρ : Context) (rule : Scope.Rule) (lines : Lines)
    (digits : SExpr → Series.Info → Prop) :
    SExpr → Writes → Writes → Nat → Nat → Prop where
  | prior {e w f n} (old : BoolTail.Formula (ρ .num) rule e w f n) : Logic ρ rule lines digits e w f n n
  | path (r : LocalRef) (hit : r.use.text ∈ ρ .flag) :
      Logic ρ rule lines digits r.name ⟨[(r.ref,.flag)],r.names⟩ ⟨[(r.ref,.flag)],r.names⟩ 1 1
  | block {stmt ss e a} (sp body : Span) (line : lines (stmt :: ss) e a) :
      Logic ρ rule lines digits (.mk (.block (.mk (stmt :: ss) e body)) sp)
        (a.marks.mark sp .flag) (a.marks.mark sp .flag) (a.height+1) 1
  | numeric {op : _root_.Surface.BinaryOp} {l r u v} (sp : Span) (kind : op = .lt ∨ op = .eq)
      (left : digits l u) (right : digits r v) :
      Logic ρ rule lines digits (.mk (.binary op l r) sp) (Series.test sp l r u v).marks
        (Series.test sp l r u v).marks (Series.test sp l r u v).height 1
  | neg {e w f n d} (sp : Span) (inner : Logic ρ rule lines digits e w f n d) :
      Logic ρ rule lines digits (.mk (.unary .not e) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1) (d+1)
  | group {e w f n d} (sp body : Span) (inner : Logic ρ rule lines digits e w f n d) :
      Logic ρ rule lines digits (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1) (d+1)
  | equal {l r u v lf rf a b i j} (sp : Span)
      (left : Logic ρ rule lines digits l u lf a i) (right : Logic ρ rule lines digits r v rf b j) :
      Logic ρ rule lines digits (.mk (.binary .eq l r) sp)
        ((Wrapped.order 16 l r u v).mark sp .flag) ((Wrapped.order 16 l r u v).mark sp .flag)
        (max a b+1) (max i j+1)
  | conj {l r u v lf rf a b i j} (sp : Span)
      (left : Logic ρ rule lines digits l u lf a i) (right : Logic ρ rule lines digits r v rf b j) :
      Logic ρ rule lines digits (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b+1) (max i j+1)

private def scanned (inner : Option Annotated.Picker) (ρ : Context) : Lines :=
  fun ss t a => ∃ pick, inner = some pick ∧ ss.all keepsSelf = true ∧
    Annotated.scan pick ρ ss t = some (.flag,a)

/-- Numeric comparisons are tried after the receiver leaf. Keep the
direct visit as the flattened one under a surrounding conjunction. -/
private def comparisonLeaf (wide : Bool) : Annotated.Picker := fun ρ e =>
  match prefixTest .group 16 ρ e with
  | some t => some t
  | none => if wide then do
      let (_,v) ← groups (selectWalk mixedValue) ρ e
      return (.flag,Sorted.flagInfo v.marks v.height)
    else none

private theorem comparisonLeaf_sound {wide j} (lines : Lines)
    (hit : comparisonLeaf wide ρ e = some (j,a)) :
    j = .flag ∧ ∃ depth, Logic ρ (available (ρ .num)) lines (numericScan ρ) e a.marks a.flat a.height depth := by
  unfold comparisonLeaf at hit
  split at hit
  · rename_i old
    obtain ⟨eq,tree⟩ := prefix_sound (old.trans hit)
    exact ⟨eq,_,.prior tree⟩
  split at hit <;> try contradiction
  unfold groups at hit
  split at hit <;> try contradiction
  rename_i op l r sp _
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨_,⟨_,check,u,left,v,right,rfl⟩,eq⟩ := hit
  have cmp : op = .lt ∨ op = .eq := by
    cases op <;> simp [comparisonOp,guard] at check ⊢
  cases eq
  exact ⟨rfl,_,.numeric sp cmp (u := u) (v := v) left right⟩

/-- The old parser is a leaf here. Every recursive descent consumes one
unit, including through a group. A path must hit the Boolean projection. -/
private def withLocals (wide : Bool) (inner : Option Annotated.Picker) : Nat → Annotated.Picker
  | 0 => fun _ _ => none
  | d+1 => fun ρ e =>
    match comparisonLeaf wide ρ e with
    | some t => some t
    | none => match e with
      | .mk (.path ⟨[x],p⟩) sp =>
        if x.text ∈ ρ .flag then some (.flag,Sorted.flagInfo ⟨[(sp,.flag)],[(p,x.text)]⟩ 1)
        else none
      | .mk (.unary .not child) sp => do
        let (_,u) ← withLocals wide inner d ρ child
        let w := u.marks.mark sp .flag
        return (.flag,⟨w,w,u.height+1⟩)
      | .mk (.block (.mk [] child _)) sp => do
        let (_,u) ← withLocals wide inner d ρ child
        let w := u.marks.mark sp .flag
        return (.flag,⟨w,w,u.height+1⟩)
      | .mk (.binary .and l r) sp => do
        let (_,u) ← withLocals wide inner d ρ l
        let (_,v) ← withLocals wide inner d ρ r
        let flat := u.flat.thenWrite v.marks
        return (.flag,⟨flat.mark sp .flag,flat,max u.height v.height + 1⟩)
      | .mk (.binary .eq l r) sp => do
        let (_,u) ← withLocals wide inner d ρ l
        let (_,v) ← withLocals wide inner d ρ r
        let w := (Wrapped.order 16 l r u.marks v.marks).mark sp .flag
        return (.flag,⟨w,w,max u.height v.height + 1⟩)
      | .mk (.block (.mk (b :: ss) t _)) sp => do
        let pick ← inner
        if (b :: ss).all keepsSelf then
          match Annotated.scan pick ρ (b :: ss) t with
          | some (.flag,u) => some (.flag,Sorted.flagInfo (u.marks.mark sp .flag) (u.height+1))
          | _ => none
        else none
      | _ => none

private theorem withLocals_sound {wide inner d j} (hit : withLocals wide inner d ρ e = some (j,a)) :
    j = .flag ∧ ∃ depth, Logic ρ (available (ρ .num)) (scanned inner ρ) (numericScan ρ) e a.marks a.flat a.height depth := by
  induction d generalizing e j a with
  | zero => contradiction
  | succ d ih =>
    simp only [withLocals] at hit
    split at hit
    · rename_i old
      exact comparisonLeaf_sound _ (old.trans hit)
    split at hit <;> try contradiction
    · split at hit <;> try contradiction
      rename_i x p sp _ mem
      cases hit
      exact ⟨rfl,_,.path ⟨x,p,sp⟩ mem⟩
    all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
    · obtain ⟨⟨_,_⟩,sub,eq⟩ := hit
      cases eq
      obtain ⟨_,t⟩ := (ih sub).2
      exact ⟨rfl,_,.neg _ t⟩
    · obtain ⟨⟨_,_⟩,sub,eq⟩ := hit
      cases eq
      obtain ⟨_,t⟩ := (ih sub).2
      exact ⟨rfl,_,.group _ _ t⟩
    · obtain ⟨⟨_,_⟩,l,⟨_,_⟩,r,eq⟩ := hit
      cases eq
      obtain ⟨_,lhs⟩ := (ih l).2
      obtain ⟨_,rhs⟩ := (ih r).2
      exact ⟨rfl,_,.conj _ lhs rhs⟩
    · obtain ⟨⟨_,_⟩,l,⟨_,_⟩,r,eq⟩ := hit
      cases eq
      obtain ⟨_,lhs⟩ := (ih l).2
      obtain ⟨_,rhs⟩ := (ih r).2
      exact ⟨rfl,_,.equal _ lhs rhs⟩
    · obtain ⟨pick,chosen,ok⟩ := hit
      split at ok <;> try contradiction
      rename_i safe
      split at ok <;> try contradiction
      rename_i val run
      cases ok
      exact ⟨rfl,_,.block _ _ (a := val) ⟨pick,chosen,safe,run⟩⟩

/-- Preserve the two previous operator traversals. Only the last
alternative also descends into numeric initializers of Boolean blocks. -/
private inductive OperatorMode where
  | paths
  | comparisons
  | initializers

private def OperatorMode.wide : OperatorMode → Bool
  | .paths => false
  | .comparisons | .initializers => true

/-- The local-only walk and each earlier field fallback remain selectable. -/
private inductive Tests where
  | locals
  | receiver (forms : Forms) (depth : Nat)
  | paths (wide : Bool)
  | bindings (depth : Nat) (paths : Bool)
  | operators (mode : OperatorMode) (depth : Nat)

private def parseValue (inner : Option Annotated.Picker) (fields : Tests) (pick : Series.Parse) : Annotated.Picker :=
  match fields with
  | .locals | .bindings _ _ | .operators _ _ => mixedValue pick
  | .paths wide => fun ρ e =>
    match mixedValue pick ρ e with
    | some t => some t
    | none => withLocals wide inner 16 ρ e
  | .receiver forms d => fun ρ e =>
    match mixedValue pick ρ e with
    | some t => some t
    | none => prefixTest forms d ρ e

private abbrev baseValue := parseValue none

private theorem base_cases {inner fields j} {pick : Series.Parse}
    (ok : parseValue inner fields pick ρ e = some (j,a)) :
    mixedValue pick ρ e = some (j,a) ∨ j = .flag ∧
      ∃ depth, Logic ρ (available (ρ .num)) (scanned inner ρ) (numericScan ρ) e a.marks a.flat a.height depth := by
  cases fields with
  | locals | bindings | operators => exact .inl ok
  | receiver forms d =>
    simp only [parseValue] at ok
    split at ok
    · rename_i old; exact .inl (old.trans ok)
    · obtain ⟨eq,t⟩ := prefix_sound ok
      exact .inr ⟨eq,_,.prior t⟩
  | paths wide =>
    simp only [parseValue] at ok
    split at ok
    · rename_i old; exact .inl (old.trans ok)
    · exact .inr (withLocals_sound ok)

private def innerTests (paths : Bool) : Tests :=
  if paths then .paths false else .receiver .group 16

private def simpleNumber : Series.Parse := fun ρ => numbers (ρ .num) 16

/-- Keep the old choices first. A nonempty Boolean block enters one level,
then uses the same typed scan for every binding and for the tail. Its
integer subexpressions can read the receiver and earlier numeric locals. -/
private def bindingValue (paths : Bool) : Nat → Series.Parse → Annotated.Picker
  | 0 => baseValue (innerTests paths)
  | d+1 => fun pick ρ e =>
    match baseValue (innerTests paths) pick ρ e with
    | some t => some t
    | none => match e with
      | .mk (.block (.mk (b :: ss) t _)) sp =>
        if (b :: ss).all keepsSelf then
          match Annotated.scan (bindingValue paths d simpleNumber) ρ (b :: ss) t with
          | some (.flag,u) => some (.flag,Annotated.enclose .flag sp u)
          | _ => none
        else none
      | _ => none

private def OperatorMode.number : OperatorMode → Series.Parse
  | .paths | .comparisons => simpleNumber
  | .initializers => grouped (selectWalk mixedValue) 16

/-- Each nonempty operand block uses the same statement walk one
level down. All siblings receive the same depth. The old binding
route remains first, including its exact marks and fuel. -/
private def operatorValue (mode : OperatorMode) : Nat → Series.Parse → Annotated.Picker
  | 0 => baseValue (.paths mode.wide)
  | n+1 => parseValue (some (operatorValue mode n mode.number)) (.paths mode.wide)

private def lineValue (fields : Tests) (pick : Series.Parse) : Annotated.Picker :=
  match fields with
  | .bindings n paths => bindingValue paths n pick
  | .operators mode n => operatorValue mode n pick
  | _ => baseValue fields pick

/-- Reuse the annotated prefix traversal. The result of an arithmetic
operand must still be numeric even when a binding is Boolean. -/
private abbrev mixedWalk (fields : Tests) := selectWalk (lineValue fields)

private theorem numeric_hit {pick : Series.Parse} :
    mixedValue pick ρ e = some (.num,a) ↔ pick ρ e = some a := by
  unfold mixedValue
  cases pick ρ e <;> simp
  split <;> simp

private theorem line_num {fields} {pick : Series.Parse}
    (ok : lineValue fields pick ρ e = some (.num,a)) : pick ρ e = some a := by
  suffices ∃ inner f, parseValue inner f pick ρ e = some (.num,a) by
    obtain ⟨_,_,hit⟩ := this
    rcases base_cases hit with old | ⟨bad,_⟩
    · exact numeric_hit.mp old
    · contradiction
  cases fields with
  | bindings n paths =>
    refine ⟨none,innerTests paths,?_⟩
    change bindingValue paths n pick ρ e = some (.num,a) at ok
    cases n with
    | zero => exact ok
    | succ n =>
      simp only [bindingValue] at ok
      split at ok
      · rename_i hit; exact hit.trans ok
      · split at ok <;> try contradiction
        split at ok <;> try contradiction
        split at ok <;> cases ok
  | operators mode n =>
    cases n with
    | zero => exact ⟨none,.paths mode.wide,ok⟩
    | succ n => exact ⟨some (operatorValue mode n mode.number),.paths mode.wide,ok⟩
  | locals => exact ⟨none,.locals,ok⟩
  | paths wide => exact ⟨none,.paths wide,ok⟩
  | receiver f n => exact ⟨none,.receiver f n,ok⟩

private def bareWalk : Walk := fun pick => Series.walk pick pick

/-- Previous schedule, specialized to the inferred-only walk. -/
def groupPick : Annotated.Picker := fun ρ e =>
  match bothPick ρ e with
  | some t => some t
  | none => groups bareWalk ρ e

/-- Earlier grouped comparisons with inferred or annotated integer bindings. -/
def innerPick : Annotated.Picker := fun ρ e =>
  match bothPick ρ e with
  | some t => some t
  | none => groups innerWalk ρ e

/-- Previous mixed prefixes without receiver tests in Boolean initializers. -/
def mixedPick : Annotated.Picker := fun ρ e =>
  match bothPick ρ e with
  | some t => some t
  | none => groups (mixedWalk .locals) ρ e

/-- Prior mixed prefixes with direct receiver comparisons. -/
def fieldPick : Annotated.Picker := fun ρ e =>
  match bothPick ρ e with
  | some t => some t
  | none => match groups (mixedWalk .locals) ρ e with
    | some t => some t
    | none => groups (mixedWalk (.receiver .neg 0)) ρ e

/-- Only retry with the full negation depth after the earlier routes miss. -/
def negPick : Annotated.Picker := fun ρ e =>
  match fieldPick ρ e with
  | some t => some t
  | none => groups (mixedWalk (.receiver .neg 16)) ρ e

/-- The conjunction route is tried only after the complete prior scan misses. -/
def joinPick : Annotated.Picker := fun ρ e =>
  match negPick ρ e with
  | some t => some t
  | none => groups (mixedWalk (.receiver .conj 16)) ρ e

private def extendPick (prior extra : Annotated.Picker) : Annotated.Picker := fun ρ e =>
  match prior ρ e with
  | some t => some t
  | none => extra ρ e

private theorem extendPick_keep {prior extra : Annotated.Picker} {j}
    (hit : prior ρ e = some (j,a)) : extendPick prior extra ρ e = some (j,a) := by
  rw [extendPick,hit]

/-- Boolean equality is a fallback for mixed bindings. -/
def equalPick : Annotated.Picker :=
  extendPick joinPick (groups (mixedWalk (.receiver .equal 16)))

/-- Try grouped Boolean initializers only after every prior choice misses. -/
def groupedPick : Annotated.Picker :=
  extendPick equalPick (groups (mixedWalk (.receiver .group 16)))

/-- Retain the exact grouped schedule before trying scoped Boolean blocks. -/
def boundPick : Annotated.Picker :=
  extendPick groupedPick (groups (mixedWalk (.bindings 16 false)))

/-- Try the mixed local/receiver logic only after all earlier hits. -/
def leafPick : Annotated.Picker :=
  extendPick boundPick (groups (mixedWalk (.bindings 16 true)))

/-- Let scoped Boolean values occur beneath operators as a final fallback. -/
def operatorPick : Annotated.Picker :=
  extendPick leafPick (groups (mixedWalk (.operators .paths 16)))

/-- Reuse the arithmetic block walk at numeric leaves of Boolean
initializers, preserving every earlier successful selection. -/
def comparisonPick : Annotated.Picker :=
  extendPick operatorPick (groups (mixedWalk (.operators .comparisons 16)))

/-- Allow the same grouped arithmetic in a nested binding initializer
as in a comparison operand, after preserving earlier schedules. -/
def nestedPick : Annotated.Picker :=
  extendPick comparisonPick (groups (mixedWalk (.operators .initializers 16)))

/-- Apply the same typed traversal at an action binding root that we
use for a binding within a Boolean block. Both start in the old scope. -/
def directPick : Annotated.Picker :=
  operatorValue .initializers 16 OperatorMode.initializers.number

def initializer : Annotated.Picker := extendPick nestedPick directPick

private theorem initial_cases {j} (ok : initializer ρ e = some (j,a)) :
    nestedPick ρ e = some (j,a) ∨ nestedPick ρ e = none ∧ directPick ρ e = some (j,a) := by
  unfold initializer extendPick at ok
  split at ok
  · rename_i old; exact .inl (old.trans ok)
  · exact .inr ⟨by assumption,ok⟩

private theorem keep_nested_pick {j} (hit : nestedPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  extendPick_keep hit

private theorem keep_comparison_pick {j} (hit : comparisonPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_nested_pick (extendPick_keep hit)

private theorem keep_operator_pick {j} (hit : operatorPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_comparison_pick (extendPick_keep hit)

private theorem keep_leaf_pick {j} (hit : leafPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_operator_pick (extendPick_keep hit)

private theorem keep_bound_pick {j} (hit : boundPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_leaf_pick (extendPick_keep hit)

private theorem keep_grouped_pick {j} (hit : groupedPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_bound_pick (extendPick_keep hit)

private theorem keep_equal_pick {j} (hit : equalPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_grouped_pick (extendPick_keep hit)

private theorem keep_join_pick {j} (hit : joinPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) :=
  keep_equal_pick (extendPick_keep hit)

private theorem keep_neg_pick {j} (hit : negPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) := by
  apply keep_join_pick
  rw [joinPick,hit]

private theorem keep_field_pick {j} (hit : fieldPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) := by
  apply keep_neg_pick
  rw [negPick,hit]

private theorem keep_pick {j} (hit : mixedPick ρ e = some (j,a)) :
    initializer ρ e = some (j,a) := by
  unfold mixedPick at hit
  apply keep_field_pick
  unfold fieldPick
  split at hit
  · exact hit
  · rw [hit]

private def Extends (prev next : Walk) : Prop :=
  ∀ {old new : Series.Parse}, (∀ {ρ e a}, old ρ e = some a → new ρ e = some a) →
    ∀ {ρ ss e a}, prev old ρ ss e = some a → next new ρ ss e = some a

private theorem inner_keep : Extends bareWalk innerWalk := by
  intro old next keep ρ ss e a hit
  induction ss generalizing ρ a with
  | nil => exact keep hit
  | cons st ss ih =>
    simp only [bareWalk,Series.walk] at hit
    split at hit <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
    obtain ⟨_,l,_,r,rfl⟩ := hit
    rw [innerWalk]
    simp only [Annotated.agrees,guard,↓reduceIte,Option.bind_eq_bind,pure,Option.bind_some,
      keep l,ih r]

private theorem mixed_keep : Extends innerWalk (mixedWalk .locals) := by
  intro old new keep ρ ss e a hit
  apply selectWalk_hit.mpr
  change Annotated.scan (mixedValue new) ρ ss e = some (.num,a)
  induction ss generalizing ρ a with
  | nil => exact numeric_hit.mpr (keep hit)
  | cons st ss ih =>
    simp only [innerWalk] at hit
    split at hit <;> try contradiction
    rename_i x path pat ann val span
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
    obtain ⟨_,check,u,l,v,r,rfl⟩ := hit
    have ag : Annotated.agrees .num ann := by
      by_cases h : Annotated.agrees .num ann = true
      · exact h
      · simp [guard,h] at check
    rw [Annotated.scan]
    simp only [numeric_hit.mpr (keep l),Option.bind_eq_bind,Option.bind_some,ag,↓reduceIte,ih r,pure]

private theorem grouped_keep {prev next d} (ext : Extends prev next)
    (hit : grouped prev d ρ e = some a) : grouped next d ρ e = some a := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    rw [grouped] at hit ⊢
    dsimp only at hit ⊢
    split at hit
    · exact hit
    split at hit <;> try contradiction
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit ⊢
      obtain ⟨x,ok,u,tree,rfl⟩ := hit
      exact ⟨x,ok,u,ext ih tree,rfl⟩
    all_goals
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit ⊢
      obtain ⟨u,l,v,r,rfl⟩ := hit
      exact ⟨u,ih l,v,ih r,rfl⟩

private theorem picker_keep {prev next j} (ext : Extends prev next)
    (hit : (match bothPick ρ e with
      | some t => some t
      | none => groups prev ρ e) = some (j,a)) :
    (match bothPick ρ e with
      | some t => some t
      | none => groups next ρ e) = some (j,a) := by
  split at hit
  · exact hit
  unfold groups at hit ⊢
  split at hit <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit ⊢
  obtain ⟨z,ok,u,l,v,r,eq⟩ := hit
  exact ⟨z,ok,u,grouped_keep ext l,v,grouped_keep ext r,eq⟩

private theorem choices {j} (ok : nestedPick ρ e = some (j,a)) :
    bothPick ρ e = some (j,a) ∨ ∃ (fields : Tests) (op : _root_.Surface.BinaryOp) (l r sp u v : _),
      (op = .lt ∨ op = .eq) ∧ e = .mk (.binary op l r) sp ∧ j = .flag ∧
      a = Series.test sp l r u v ∧ grouped (mixedWalk fields) 15 ρ l = some u ∧
      grouped (mixedWalk fields) 15 ρ r = some v := by
  have chosen : bothPick ρ e = some (j,a) ∨
      ∃ fields, groups (mixedWalk fields) ρ e = some (j,a) := by
    unfold nestedPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.operators .initializers 16,ok⟩
    rename_i comparison
    replace ok := comparison.trans ok
    unfold comparisonPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.operators .comparisons 16,ok⟩
    rename_i previous
    replace ok := previous.trans ok
    unfold operatorPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.operators .paths 16,ok⟩
    rename_i saved
    replace ok := saved.trans ok
    unfold leafPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.bindings 16 true,ok⟩
    rename_i prior
    replace ok := prior.trans ok
    unfold boundPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.bindings 16 false,ok⟩
    rename_i earlier
    replace ok := earlier.trans ok
    unfold groupedPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.receiver .group 16,ok⟩
    rename_i prev
    replace ok := prev.trans ok
    unfold equalPick extendPick at ok
    split at ok
    case h_2 => exact .inr ⟨.receiver .equal 16,ok⟩
    rename_i old
    replace ok := old.trans ok
    unfold joinPick at ok
    split at ok
    case h_2 => exact .inr ⟨.receiver .conj 16,ok⟩
    rename_i prior
    replace ok := prior.trans ok
    unfold negPick at ok
    split at ok
    · rename_i inner
      replace prior := inner.trans ok
      unfold fieldPick at prior
      split at prior
      · rename_i hit; exact .inl (hit.trans prior)
      split at prior
      · rename_i hit; exact .inr ⟨.locals,hit.trans prior⟩
      · exact .inr ⟨.receiver .neg 0,prior⟩
    · exact .inr ⟨.receiver .neg 16,ok⟩
  clear ok
  rcases chosen with hit | chosen
  · exact .inl hit
  obtain ⟨fields,ok⟩ := chosen
  unfold groups at ok
  split at ok <;> try contradiction
  rename_i op l r sp
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,check,u,left,v,right,eq⟩ := ok
  have cmp : op = .lt ∨ op = .eq := by
    cases op <;> simp [comparisonOp,guard] at check ⊢
  cases eq
  exact .inr ⟨fields,op,l,r,sp,u,v,cmp,rfl,rfl,rfl,left,right⟩

abbrev Rule := Context → SExpr → DualTail.Kind → Series.Info → Prop
abbrev Hit (pick : Annotated.Picker) : Rule := fun ρ e j a => pick ρ e = some (j,a)

/-- The receiver fixes the schema and header. Keep direct and flattened
execution, since either can be selected higher in the arithmetic tree. -/
structure ArithmeticAt (s : Schema) (h : Header) (d : Nat) (ρ : Context)
    (e : SExpr) (a : Series.Info) : Prop where
  probeAt : ∀ {st id depth}, Lookup.Present (Fusion.access h ρ) id st a.marks → d ≤ depth →
    (needsContextAt depth e).run st = .ok (Fragment.needsContext d e,st) ∧ untypedLiteral e = literalForm e
  runs : ∀ {p}, Syntax.Located p e →
    Lookup.RunIf PlainScope (Fusion.access h ρ) s (view h) e a.marks a.height ∧
    Lookup.FlatIf PlainScope (Fusion.access h ρ) s (view h) e a.flat a.height
  translate : ∀ {id Γ cx outer}, DualTail.Env h ρ Γ cx → PlainScope cx.st → cx.unit = 0 →
    NamedLt.Plain cx.st → Scalar s id cx.st → Syntax.Located outer e →
    (∀ p, Syntax.Inside outer p → bvAt cx p = none) →
    Scope.Available id cx e a.marks a.flat → ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩

/-- At the checked stage a receiver leaf also carries its independent
inference in the receiver-only environment. No checker state enters. -/
inductive Resolved (s : Schema) (h : Header) : Rule where
  | prior {ρ e j a : _} (ok : Annotated.typedPick 16 ρ e = some (j,a)) : Resolved s h ρ e j a
  | field {ρ : Context} {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
      (rev : Bool) (r : FieldLt) (input : Input s (view h) (comparisonTerm op rev r)) :
      Resolved s h ρ (comparisonTerm op rev r) .flag (fieldInfo r)
  | pair {ρ : Context} {e w : _}
      (test : Scope.Test (ρ .num) (Scope.resolved s (view h) (ρ .num)) e w 3) :
      Resolved s h ρ e .flag ⟨w,w,3⟩
  | arithmetic {ρ u : _} (r : Computed) (left : Annotated.Operand ρ r.lhs u)
      (input : Input s (view h) r.rhs) : Resolved s h ρ r.term .flag (r.info u)
  | swapped {ρ u : _} (r : Computed) (right : Annotated.Operand ρ r.lhs u)
      (input : Input s (view h) r.rhs) : Resolved s h ρ r.swapped .flag (r.swappedInfo u)
  | equal {ρ u : _} (r : Computed) (right : Annotated.Operand ρ r.lhs u)
      (input : Input s (view h) r.rhs) : Resolved s h ρ (r.receiverTerm .eq) .flag (r.swappedInfo u)
  | sumEqual {ρ u : _} (r : Computed) (left : Annotated.Operand ρ r.lhs u)
      (input : Input s (view h) r.rhs) : Resolved s h ρ (r.arithmeticTerm .eq) .flag (r.info u)
  | calculated {ρ : Context} {e w n : _}
      (test : Scope.Test (ρ .num) (Scope.resolved s (view h) (ρ .num)) e w n)
      (small : n ≤ 16) : Resolved s h ρ e .flag ⟨w,w,n⟩

  | groupedPair {ρ : Context} {op : _root_.Surface.BinaryOp} {l r sp : _} {u v : Series.Info}
      (cmp : op = .lt ∨ op = .eq)
      (left : Grouped.Trace s (view h) .operand (ρ .num) 15 l u.marks u.flat u.height)
      (right : Grouped.Trace s (view h) .operand (ρ .num) 15 r v.marks v.flat v.height) :
      Resolved s h ρ (.mk (.binary op l r) sp) .flag (Series.test sp l r u v)

  | innerPair {ρ : Context} {op : _root_.Surface.BinaryOp} {l r sp : _} {u v : Series.Info}
      (cmp : op = .lt ∨ op = .eq) (left : ArithmeticAt s h 15 ρ l u)
      (right : ArithmeticAt s h 15 ρ r v) :
      Resolved s h ρ (.mk (.binary op l r) sp) .flag (Series.test sp l r u v)

  /-- A new root is selected only on a miss of the earlier routes.
  Its receiver evidence comes from independent source inference. -/
  | direct {ρ e j a : _} {env : Env} {want i}
      (miss : nestedPick ρ e = none) (hit : directPick ρ e = some (j,a))
      (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
      (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
      (val : expr s h.1.isSome 16 env false want e = some i) :
      Resolved s h ρ e j a

/-- A guard keeps every earlier local selection. Only a miss can
consult the same rule as a binding, and the result must be Boolean. -/
def GuardHit (rule : Rule) (ρ : Context) (c : SExpr) (a : Series.Info) : Prop :=
  Annotated.typedPick 16 ρ c = some (.flag,a) ∨
    Annotated.typedPick 16 ρ c = none ∧ rule ρ c .flag a

/-- A projection on the receiver after removing an empty scope or
substituting a freshly bound state alias. This tests only field eligibility.
The original AST still determines every position, write and execution. -/
def receiverField (base : Span) (f : Ident) (proj : Span) : SExpr :=
  .mk (.field (.mk .selfValue base) f) proj

def scopedField (base body group : Span) (f : Ident) (proj : Span) : SExpr :=
  .mk (.field (.mk (.block (.mk [] (.mk .selfValue base) body)) group) f) proj

def scopedMarks (base group proj : Span) : Writes :=
  ⟨[(proj,.number),(group,.state),(base,.state)],[]⟩

/-- The receiver spine stores block and expression spans separately,
outermost first. Type writes fold from the self leaf back out. -/
abbrev Layers := List (Span × Span)

def wrapSelf (base : Span) : Layers → SExpr
  | [] => .mk .selfValue base
  | (b,g) :: gs => .mk (.block (.mk [] (wrapSelf base gs) b)) g

def wrapTypes (base : Span) : Layers → TypeWrites
  | [] => [(base,.state)]
  | (_,g) :: gs => (g,.state) :: wrapTypes base gs

def wrappedField (base body group : Span) (gs : Layers) (f : Ident) (proj : Span) : SExpr :=
  .mk (.field (.mk (.block (.mk [] (wrapSelf base gs) body)) group) f) proj

def wrappedMarks (base group : Span) (gs : Layers) (proj : Span) : Writes :=
  ⟨(proj,.number) :: (group,.state) :: wrapTypes base gs,[]⟩

/-- Receiver-local integer literals are visited in source order. The
recording list is reversed for the checker's right fold, with self last
in execution order. The bindings cannot replace the implicit receiver. -/
def receiverLocals (base : Span) : List SStmt → Option TypeWrites
  | [] => some [(base,.state)]
  | .let_ (.mk (.path ⟨[x],_⟩) _) ann (.mk (.int _) valueSpan) _ :: rest => do
    if x.text ≠ "self" ∧ Annotated.agrees .num ann then
      return (← receiverLocals base rest) ++ [(valueSpan,.number)]
    else none
  | _ => none

/-- Each copy reads the incoming context. Only the remaining siblings see
the new binding. The height check keeps the literal schedule unchanged. -/
def receiverCopies (base : Span) : Context → List SStmt → Option Writes
  | _, [] => some ⟨[(base,.state)],[]⟩
  | ρ, .let_ (.mk (.path ⟨[x],_⟩) _) ann e _ :: rest => do
    if x.text ≠ "self" ∧ Annotated.agrees .num ann then
      let some (.num,u) := Annotated.typedPick 16 ρ e | none
      if u.height ≤ 1 then
        return u.marks.thenWrite (← receiverCopies base (push ρ x.text .num) rest)
      else none
    else none
  | _, _ => none

/-- Admit only empty groups around the existing numeric leaves.
The typed picker still resolves every use in the incoming scope. -/
private def copyShape : Nat → SExpr → Bool
  | 0, _ => false
  | _+1, .mk (.path _) _ | _+1, .mk (.int _) _ => true
  | n+1, .mk (.block (.mk [] e _)) _ => copyShape n e
  | _, _ => false

/-- Add and subtract trees allow empty groups at any operand, including the root.
The picker checks every leaf before its binder enters scope. -/
private def arithmeticShape : Nat → SExpr → Bool
  | 0, _ => false
  | _+1, .mk (.path _) _ | _+1, .mk (.int _) _ => true
  | n+1, .mk (.block (.mk [] e _)) _ => arithmeticShape n e
  | n+1, .mk (.binary .add l r) _ | n+1, .mk (.binary .sub l r) _ =>
    arithmeticShape n l && arithmeticShape n r
  | _, _ => false

private def groupedArithmetic : SExpr → Bool
  | .mk (.block (.mk [] e _)) _ => arithmeticShape 15 e
  | _ => false

/-- Earlier root filters remain available for exact schedule comparisons. -/
private inductive ArithmeticRoots where
  | leaves | grouped | trees | fields | enclosed | bindings | mixedBindings | tested | negated

private def permits : ArithmeticRoots → SExpr → Bool
  | .leaves, e => copyShape 16 e
  | .grouped, e => copyShape 16 e || groupedArithmetic e
  | .negated, e | .tested, e | .mixedBindings, e | .bindings, e | .enclosed, e | .fields, e | .trees, e => arithmeticShape 16 e

private theorem copy_tree {n : Nat} {e : SExpr} (h : copyShape n e) : arithmeticShape n e := by
  induction n generalizing e with
  | zero => simp [copyShape] at h
  | succ n ih =>
    rw [copyShape.eq_def] at h
    split at h <;> try contradiction
    all_goals try rfl
    rename_i same
    cases Nat.succ.inj same
    exact ih h

private theorem permits_tree {ops : ArithmeticRoots} {e : SExpr} (hit : permits ops e) :
    permits .trees e := by
  cases ops with
  | negated | tested | mixedBindings | bindings | enclosed | fields | trees => exact hit
  | leaves => exact copy_tree hit
  | grouped =>
    rcases Bool.or_eq_true_iff.mp hit with leaf | group
    · exact copy_tree leaf
    · rw [groupedArithmetic.eq_def] at group
      split at group <;> try contradiction
      exact group

private def sameFields (label : String) : Nat → SExpr → Bool
  | 0, _ => false
  | n+1, .mk (.binary _ l r) _ => sameFields label n l && sameFields label n r
  | _+1, .mk (.field _ g) _ => g.text == label
  | _+1, .mk (.int _) _ | _+1, .mk (.path _) _ => true
  | _+1, _ => false

/-- The older picker has priority, including on grouped locals. On a miss
the numeric induction checks every path in the incoming scope. -/
private def prefixPick : Option Ident → Annotated.Picker
  | none => Annotated.typedPick 16
  | some f => fun ρ e =>
    match Annotated.typedPick 16 ρ e with
    | some t => some t
    | none => if sameFields f.text 16 e then (numbers (ρ .num) 16 e).map (Prod.mk .num) else none

/-- Stop at a numeric subtree whenever its field labels already agree.
Groups and arithmetic consume a layer of structural fuel. The binding
walk uses this same smaller budget for each initializer and the tail. -/
private def enclosed (steps : Walk) (bindings : Bool) (f : Ident) : Nat → Series.Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e =>
    if sameFields f.text 16 e then numbers (ρ .num) (d+1) e
    else match e with
      | .mk (.block (.mk [] t _)) sp => (enclosed steps bindings f d ρ t).map (Series.enclose sp)
      | .mk (.block (.mk (b::ss) t _)) sp =>
        if bindings && (b::ss).all keepsSelf then
          (steps (enclosed steps bindings f d) ρ (b::ss) t).map (Series.enclose sp)
        else none
      | .mk (.binary .add l r) sp => do
        return Series.combine d .add sp l r (← enclosed steps bindings f d ρ l) (← enclosed steps bindings f d ρ r)
      | .mk (.binary .sub l r) sp => do
        return Series.combine d .sub sp l r (← enclosed steps bindings f d ρ l) (← enclosed steps bindings f d ρ r)
      | _ => none

private def ArithmeticRoots.bind : ArithmeticRoots → Bool
  | .mixedBindings | .bindings => true
  | _ => false

private def ArithmeticRoots.walk : ArithmeticRoots → Walk
  | .mixedBindings => selectWalk mixedValue
  | _ => innerWalk

private def scopedPick (ops : ArithmeticRoots) : Bool → Option Ident → Annotated.Picker
  | true, some f => fun ρ e =>
    match prefixPick (some f) ρ e with
    | some t => some t
    | none => (enclosed ops.walk ops.bind f 16 ρ e).map (Prod.mk .num)
  | _, label => prefixPick label

/-- A comparison in a numeric block can use either order of arithmetic
operands. All receiver projections must agree with the enclosing field. -/
private def fieldTest (f : Ident) : Annotated.Picker := fun ρ e =>
  match e with
  | .mk (.binary op l r) sp => do
    guard (comparisonOp op && sameFields f.text 16 l && sameFields f.text 16 r)
    return (.flag,Series.test sp l r (← numbers (ρ .num) 15 l) (← numbers (ρ .num) 15 r))
  | _ => none

private def testedValue (f : Ident) (pick : Series.Parse) : Annotated.Picker :=
  extendPick (mixedValue pick) (fieldTest f)

private def notInfo (sp : Span) (u : Series.Info) : Series.Info :=
  let w := u.marks.mark sp .flag
  ⟨w,w,u.height+1⟩

/-- One negation of a checked numeric comparison. Its root is recorded
after both operands and the comparison itself. -/
private def negatedValue (f : Ident) (pick : Series.Parse) : Annotated.Picker :=
  extendPick (testedValue f pick) fun ρ e => match e with
    | .mk (.unary .not child) sp =>
      (fieldTest f ρ child).map fun t => (.flag,notInfo sp t.2)
    | _ => none

private def testedPick (f : Ident) : Annotated.Picker :=
  extendPick (scopedPick .mixedBindings true (some f)) fun ρ e =>
    (enclosed (selectWalk (testedValue f)) true f 16 ρ e).map (Prod.mk .num)

/-- Keep the whole previous initializer on success, even if the new
walk could make a different choice deeper inside the block. -/
private def checkedPrefixPick (ops : ArithmeticRoots) : Bool → Option Ident → Annotated.Picker
  | true, some f =>
    match ops with
    | .negated => extendPick (testedPick f) fun ρ e =>
        (enclosed (selectWalk (negatedValue f)) true f 16 ρ e).map (Prod.mk .num)
    | .tested => testedPick f
    | _ => scopedPick ops true (some f)
  | _, field => prefixPick field

private def eligiblePrefix (ops : ArithmeticRoots) (field : Option Ident) (ρ : Context)
    (e : SExpr) : Bool → Bool
  | false => permits ops e || field.any (fun f => sameFields f.text 16 e)
  | true => (permits ops e || field.any (fun f => sameFields f.text 16 e)) ||
      (prefixPick field ρ e).isNone

/-- Siblings reuse initializer fuel. Reserve three units per additional
level of the tallest initializer, with no surcharge on old schedules. -/
private def scanGroups (ops : ArithmeticRoots) (wrap : Bool) (field : Option Ident) (base : Span) : Context → List SStmt → Option (Writes × Nat)
  | _, [] => some (⟨[(base,.state)],[]⟩,0)
  | ρ, .let_ (.mk (.path ⟨[x],_⟩) _) ann e _ :: rest => do
    if x.text ≠ "self" ∧ Annotated.agrees .num ann then
      let some (.num,u) := checkedPrefixPick ops wrap field ρ e | none
      if u.height ≤ 1 ∨ (u.height ≤ 16 ∧ eligiblePrefix ops field ρ e wrap) then
        let (v,n) ← scanGroups ops wrap field base (push ρ x.text .num) rest
        return (u.marks.thenWrite v,max (3*(u.height-1)) n)
      else none
    else none
  | _, _ => none

def receiverGroups (base : Span) : Context → List SStmt → Option (Writes × Nat) :=
  scanGroups .trees false none base

def receiverNumbers (f : Ident) (base : Span) : Context → List SStmt → Option (Writes × Nat) :=
  scanGroups .negated true (some f) base

def copyMarks (group : Span) (u : Writes) (proj : Span) : Writes :=
  (u.mark group .state).mark proj .number

def localField (base body group : Span) (ls : List SStmt) (f : Ident) (proj : Span) : SExpr :=
  .mk (.field (.mk (.block (.mk ls (.mk .selfValue base) body)) group) f) proj

def localMarks (group : Span) (ps : TypeWrites) (proj : Span) : Writes :=
  ⟨(proj,.number) :: (group,.state) :: ps,[]⟩

def aliasMarks (v : Span) (r : FieldLt) (u : Ident) (path sp : Span) : Writes :=
  (Writes.mk [(v,.state)] []).thenWrite
    ((Writes.mk r.marks [(path,u.text)]).thenWrite ⟨[(sp,.state)],[]⟩)

/-- An integer comparison on a state alias. The receiver records its
lexical path independently of the field and the comparison operator. -/
def aliasTest (op : _root_.Surface.BinaryOp) (r : FieldLt) (u : Ident) (path : Span) : SExpr :=
  .mk (.binary op (.mk (.field (.mk (.path ⟨[u],path⟩) r.base) r.field) r.proj)
    (.mk (.int r.value) r.rhs)) r.root

/-- The operands keep their source positions. A deferred literal can
be visited second by the checker even when it occurs first in the AST.
In FieldLt, rhs is always the literal span, regardless of this order. -/
def aliasInOrder (rev : Bool) (op : _root_.Surface.BinaryOp) (r : FieldLt)
    (u : Ident) (path : Span) : SExpr :=
  if rev then
    .mk (.binary op (.mk (.int r.value) r.rhs)
      (.mk (.field (.mk (.path ⟨[u],path⟩) r.base) r.field) r.proj)) r.root
  else aliasTest op r u path

/-- One action scope. Guards retain it. A binding extends it only for
the suffix, and the ordinary action let pays two calls before recursion. -/
inductive Steps (rule : Rule) (sp : Span) : Context → List SStmt → Writes → Nat → Prop where
  | done {ρ : _} : Steps rule sp ρ [] ⟨[(sp,.state)],[]⟩ 3
  | requireStep {ρ c q ss a w k : _} (ok : GuardHit rule ρ c a)
      (rest : Steps rule sp ρ ss w k) :
      Steps rule sp ρ (.require c q :: ss) (a.marks.thenWrite w) (max (3*a.height+2) (k+1))
  | letStep (b : Sequential.Binding) {ρ j ss a w k ann : _}
      (agree : Annotated.agrees j ann)
      (name : b.binder.text ≠ "self") (root : ValueRoot b.value)
      (ok : rule ρ b.value j a)
      (rest : Steps rule sp (push ρ b.binder.text j) ss w k) :
      Steps rule sp ρ (Annotated.stmt b ann :: ss) (a.marks.thenWrite w) (max (3*a.height+3) (k+2))
  | groupedStep (x : Ident) (lhs pat base body group : Span) (f : Ident) (proj pos : Span)
      {ρ ss w k a : _} (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ ((Sequential.Binding.mk x lhs pat (scopedField base body group f proj) pos).stmt :: ss)
        ((scopedMarks base group proj).thenWrite w) (max 12 (k+2))
  | groupedIntStep (x : Ident) (lhs pat base body group : Span) (f : Ident) (proj pos : Span)
      {ρ ss w k a ann : _} (agree : Annotated.agrees .num (some ann))
      (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ (Annotated.stmt ⟨x,lhs,pat,scopedField base body group f proj,pos⟩
        (some ann) :: ss)
        ((scopedMarks base group proj).thenWrite w) (max 12 (k+2))
  | wrapStep (x : Ident) (lhs pat base body group : Span) (gs : Layers) (f : Ident) (proj pos : Span)
      {ρ ss w k a ann : _} (limit : gs.length ≤ 15) (agree : Annotated.agrees .num ann)
      (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ (Annotated.stmt ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩ ann :: ss)
        ((wrappedMarks base group gs proj).thenWrite w) (max (2*gs.length+12) (k+2))
  | localStep (x : Ident) (lhs pat base body group : Span) {b ls ps : _} (f : Ident) (proj pos : Span)
      {ρ ss w k a ann : _} (steps : receiverLocals base (b::ls) = some ps) (agree : Annotated.agrees .num ann)
      (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss)
        ((localMarks group ps proj).thenWrite w) (max (2*(b::ls).length+12) (k+2))
  | copyStep (x : Ident) (lhs pat base body group : Span) {b ls ps : _} (f : Ident) (proj pos : Span)
      {ρ ss w k a ann : _} (steps : receiverCopies base ρ (b::ls) = some ps) (agree : Annotated.agrees .num ann)
      (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss)
        ((copyMarks group ps proj).thenWrite w) (max (2*(b::ls).length+12) (k+2))
  | groupStep (x : Ident) (lhs pat base body group : Span) {b ls ps extra : _} (f : Ident) (proj pos : Span)
      {ρ ss w k a ann : _} (steps : receiverGroups base ρ (b::ls) = some (ps,extra)) (agree : Annotated.agrees .num ann)
      (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss)
        ((copyMarks group ps proj).thenWrite w) (max (2*(b::ls).length+extra+12) (k+2))
  | fieldStep (x : Ident) (lhs pat base body group : Span) {b ls ps extra : _} (f : Ident) (proj pos : Span)
      {ρ ss w k a ann : _} (steps : receiverNumbers f base ρ (b::ls) = some (ps,extra)) (agree : Annotated.agrees .num ann)
      (name : x.text ≠ "self")
      (slot : rule ρ (receiverField base f proj) .num a)
      (rest : Steps rule sp (push ρ x.text .num) ss w k) :
      Steps rule sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss)
        ((copyMarks group ps proj).thenWrite w) (max (2*(b::ls).length+extra+12) (k+2))
  | stateStep (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
      {ρ a : _} (name : x.text ≠ "self") (same : u.text = x.text)
      (slot : rule ρ (receiverField r.base r.field r.proj) .num a) :
      Steps rule sp ρ [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (r.term (.path ⟨[u],path⟩)) q] (aliasMarks v r u path sp) 13
  | stateEqStep (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
      {ρ a : _} (name : x.text ≠ "self") (same : u.text = x.text)
      (slot : rule ρ (receiverField r.base r.field r.proj) .num a) :
      Steps rule sp ρ [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (aliasTest .eq r u path) q] (aliasMarks v r u path sp) 13
  | stateRevStep (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
      {ρ a : _} (name : x.text ≠ "self") (same : u.text = x.text)
      (slot : rule ρ (receiverField r.base r.field r.proj) .num a) :
      Steps rule sp ρ [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (aliasInOrder true .eq r u path) q] (aliasMarks v r u path sp) 13

/-- Original constructor interface for local guards. -/
theorem Steps.guard {rule : Rule} {sp : Span} {ρ c q ss a w k : _}
    (ok : Annotated.typedPick 16 ρ c = some (.flag,a)) (rest : Steps rule sp ρ ss w k) :
    Steps rule sp ρ (.require c q :: ss) (a.marks.thenWrite w) (max (3*a.height+2) (k+1)) :=
  .requireStep (.inl ok) rest

/-- Original local-only plans remain the schema-independent specialization. -/
abbrev Plan := Steps (Hit (Annotated.typedPick 16))
/-- A syntactic plan still needs independent field resolution. -/
abbrev Proposed := Steps (Hit initializer)

private theorem Steps.map {P Q : Rule} (plan : Steps P sp ρ ss w k)
    (lift : ∀ {ρ e j a}, P ρ e j a → Q ρ e j a) : Steps Q sp ρ ss w k := by
  induction plan with
  | done => exact .done
  | requireStep ok _ ih =>
    exact .requireStep (ok.imp_right fun ⟨miss,more⟩ => ⟨miss,lift more⟩) ih
  | letStep b ag name root ok _ ih => exact .letStep b ag name root (lift ok) ih
  | groupedStep x l p base b g f proj q name slot _ ih =>
    exact .groupedStep x l p base b g f proj q name (lift slot) ih
  | groupedIntStep x l p base b g f proj q agree name slot _ ih =>
    exact .groupedIntStep x l p base b g f proj q agree name (lift slot) ih
  | wrapStep x l p base b g gs f proj q lim agree name slot _ ih =>
    exact .wrapStep x l p base b g gs f proj q lim agree name (lift slot) ih
  | localStep x l p base b g f proj q lim agree name slot _ ih =>
    exact .localStep x l p base b g f proj q lim agree name (lift slot) ih
  | copyStep x l p base b g f proj q lim agree name slot _ ih =>
    exact .copyStep x l p base b g f proj q lim agree name (lift slot) ih
  | groupStep x l p base b g f proj q lim agree name slot _ ih =>
    exact .groupStep x l p base b g f proj q lim agree name (lift slot) ih
  | fieldStep x l p base b g f proj q lim agree name slot _ ih =>
    exact .fieldStep x l p base b g f proj q lim agree name (lift slot) ih
  | stateStep x l p v pos r u path q name same slot =>
    exact .stateStep x l p v pos r u path q name same (lift slot)
  | stateEqStep x l p v pos r u path q name same slot =>
    exact .stateEqStep x l p v pos r u path q name same (lift slot)
  | stateRevStep x l p v pos r u path q name same slot =>
    exact .stateRevStep x l p v pos r u path q name same (lift slot)

private theorem local_hit {j} (ok : Annotated.typedPick 16 ρ e = some (j,a)) :
    initializer ρ e = some (j,a) := by
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,sumPick,pathPick,equalityPick,literalPick,less,forward,ok]

private theorem Plan.extend (plan : Plan sp ρ ss w k) : Proposed sp ρ ss w k :=
  Steps.map plan fun ok => local_hit ok

private theorem guard_input (ok : GuardHit (Hit initializer) ρ e a) :
    initializer ρ e = some (.flag,a) :=
  ok.elim local_hit fun more => more.2

private theorem guard_resolved (ok : GuardHit (Resolved s h) ρ e a) :
    Resolved s h ρ e .flag a :=
  ok.elim Resolved.prior fun more => more.2

/-- The inferred binding rule remains a specialization with no annotation. -/
theorem Plan.bind (b : Sequential.Binding) {ρ j ss a w k}
    (name : b.binder.text ≠ "self") (root : ValueRoot b.value)
    (ok : Annotated.typedPick 16 ρ b.value = some (j,a))
    (rest : Plan sp (push ρ b.binder.text j) ss w k) :
    Plan sp ρ (b.stmt :: ss) (a.marks.thenWrite w) (max (3*a.height+3) (k+2)) :=
  .letStep b (ann := none) rfl name root ok rest

private theorem value {j} (ok : Annotated.typedPick 16 ρ e = some (j,a)) :
    Annotated.ScopedValue j ρ e a :=
  Annotated.typedPick_sound ⟨"S",[],[("n",.int)]⟩ (Witness.Compare.stepWith []) 16 ok

private theorem selected {j} (hit : arithmeticPick ρ e = some (j,a)) :
    pathPick ρ e = some (j,a) ∨ ∃ (r : Computed) (u : Series.Info) (op : _root_.Surface.BinaryOp),
      Annotated.Operand ρ r.lhs u ∧ j = .flag ∧ (op = .lt ∨ op = .eq) ∧
        ((e = r.arithmeticTerm op ∧ a = r.info u) ∨ (e = r.receiverTerm op ∧ a = r.swappedInfo u)) := by
  have number {r : Computed} {u}
      (ok : Annotated.arithmetic (Annotated.typedPick 16) 15 ρ r.lhs = some u) :
      Annotated.Operand ρ r.lhs u :=
    Annotated.arithmetic_operand (Annotated.arithmetic_sound (pick := Annotated.typedPick 16)
      (fun hit => value hit) (by decide) ok)
  have found (p : Option Computed)
      (schedule : Computed → Series.Info → Series.Info) (ok : (do
      let r ← p
      let u ← Annotated.arithmetic (Annotated.typedPick 16) 15 ρ r.lhs
      return (DualTail.Kind.flag,schedule r u)) = some (j,a)) :
      ∃ r u, p = some r ∧ Annotated.Operand ρ r.lhs u ∧ j = .flag ∧ a = schedule r u := by
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨r,pick,u,operand,eq⟩ := ok
    cases eq
    exact ⟨r,u,pick,number operand,rfl,rfl⟩
  unfold arithmeticPick at hit
  split at hit
  case h_2 =>
    obtain ⟨r,u,pick,num,rfl,rfl⟩ := found (computedEqual e) Computed.info hit
    refine .inr ⟨r,u,.eq,num,rfl,.inr rfl,.inl ⟨?_,rfl⟩⟩
    unfold computedEqual at pick
    split at pick <;> cases pick <;> rfl
  rename_i prev
  have again := prev.trans hit
  unfold receiverPick at again
  split at again
  case h_2 =>
    obtain ⟨r,u,pick,num,rfl,rfl⟩ := found (receiverEqual e) Computed.swappedInfo again
    refine .inr ⟨r,u,.eq,num,rfl,.inr rfl,.inr ⟨?_,rfl⟩⟩
    unfold receiverEqual at pick
    split at pick <;> cases pick <;> rfl
  rename_i old
  have success := old.trans again
  unfold orderedPick sumPick at success
  split at success
  · rename_i prior
    split at prior
    · exact .inl (by rename_i ok; exact ok.trans (prior.trans success))
    obtain ⟨r,u,pick,num,rfl,rfl⟩ := found (computed e) Computed.info (prior.trans success)
    refine .inr ⟨r,u,.lt,num,rfl,.inl rfl,.inl ⟨?_,rfl⟩⟩
    unfold computed at pick
    split at pick <;> cases pick <;> rfl
  obtain ⟨r,u,pick,num,rfl,rfl⟩ := found (receiverFirst e) Computed.swappedInfo success
  refine .inr ⟨r,u,.lt,num,rfl,.inl rfl,.inr ⟨?_,rfl⟩⟩
  unfold receiverFirst at pick
  split at pick <;> cases pick <;> rfl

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

/-- The receiver-only term observes exactly one lexical lookup.
Earlier action locals can be of either sort and may shadow one another. -/
private theorem field_input {env want i rev op} {r : FieldLt} (placed : Syntax.Placed h.2)
    (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (val : expr s h.1.isSome 16 env false want (comparisonTerm op rev r) = some i) :
    Input s (view h) (comparisonTerm op rev r) ∧ 3 ≤ i.size.nodes := by
  have signature := receiver_signature sig has
  constructor
  · refine ⟨placed.guardSignature,signature,rfl,16,false,want,i,?_⟩
    cases rev <;>
      simpa only [Mixed.infer,view,comparisonTerm,expr,needsContext,same,Sequential.locals,
        List.map_nil,List.nil_append,formalNames,has,Syntax.guardSignature,Option.isSome_some,
        Bool.false_eq_true,↓reduceIte] using val
  · cases rev <;> simp only [comparisonTerm,Bool.false_eq_true,↓reduceIte] at val
    all_goals
      obtain ⟨_,_,_,_,l,rhs,_,size,_⟩ := Operands.sizes_of val
      rw [expr] at l rhs
      simp only [pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at l rhs
      rw [size]
    · obtain ⟨_,_,_,_,_,_,rfl⟩ := l
      obtain ⟨_,_,rfl⟩ := rhs
      simp [node,leaf]
      omega
    · obtain ⟨_,_,rfl⟩ := l
      obtain ⟨_,_,_,_,_,_,rfl⟩ := rhs
      simp [node,leaf]
      omega

/-- Only the projection can be moved to the receiver view. The path
must keep its lexical evidence from the incoming action scope. -/
private theorem projection_input {base f proj env w t d}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (sub : expr s h.1.isSome (d+2) env false w (.mk (.field (.mk .selfValue base) f) proj) = some t) :
    Input s (view h) (.mk (.field (.mk .selfValue base) f) proj) ∧ 2 ≤ t.size.nodes := by
  have signature := receiver_signature sig has
  constructor
  · refine ⟨placed.guardSignature,signature,rfl,d+2,false,w,t,?_⟩
    simpa only [Mixed.infer,view,expr,same,Sequential.locals,List.map_nil,
      List.nil_append,formalNames,has,Syntax.guardSignature,Option.isSome_some,↓reduceIte] using sub
  · simp only [expr,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at sub
    obtain ⟨_,⟨_,_,rfl⟩,_,_,_,_,rfl⟩ := sub
    exact Nat.le_refl 2

/-- Follow the demands that independent inference actually used. Only
self is moved to the receiver view. All path hits stay in the incoming
numeric scope even when a later Boolean will hide an integer. -/
private theorem resolveNumbers {ns flat n d env want i}
    (tree : Scope.Number (available ns) e w flat n)
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (val : expr s h.1.isSome d env false want e = some i) :
    Scope.Number (Scope.resolved s (view h) ns) e w flat n ∧ n ≤ d ∧ n ≤ i.size.nodes := by
  induction tree generalizing d want i with
  | use ref hit =>
    cases d with
    | zero => contradiction
    | succ d =>
      unfold LocalRef.name at val
      simp only [expr,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      exact ⟨.use ref hit,by omega,Nat.le_refl _⟩
  | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      refine ⟨?_,by omega,by simp [node,leaf]⟩
      first | exact .lit _ _ | exact .negative _ _ _
  | field ref base f sp hit =>
    change ref = .receiver at hit
    subst ref
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := by
      match d with
      | 0 | 1 => simp [expr] at val
      | j+2 => exact ⟨j,rfl⟩
    obtain ⟨input,size⟩ := projection_input placed sig has same val
    exact ⟨.field .receiver base f sp ⟨input,by simp [FieldCopy.Base.paths]⟩,by omega,size⟩
  | pair sp arith chain _ _ il ir | more sp arith chain _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of val
      obtain ⟨left,dl,sl⟩ := il l
      obtain ⟨right,dr,sr⟩ := ir r
      refine ⟨?_,by omega,by simp [size,node]; omega⟩
      first | exact .pair sp arith chain left right | exact .more sp arith chain left right

/-- Resolve a comparison at the depth actually supplied by its parent.
Only independent inference can discharge the receiver field lookup. -/
private theorem resolveTest {ns n d env want i}
    (tree : Scope.Test ns (available ns) e w n)
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (val : expr s h.1.isSome d env false want e = some i) :
    Scope.Test ns (Scope.resolved s (view h) ns) e w n ∧ n ≤ d ∧ n ≤ i.size.nodes := by
  cases tree with
  | compare sp cmp left right =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of val
      obtain ⟨x,dx,sx⟩ := resolveNumbers left placed sig has same l
      obtain ⟨y,dy,sy⟩ := resolveNumbers right placed sig has same r
      exact ⟨.compare sp cmp x y,by omega,by simp [size,node]; omega⟩

/-- Resolve numeric leaves using the actual independent inference of each
operand. Both children share depth, while their node charges add. -/
private theorem resolveFormula {ns n f d env want i}
    (tree : BoolTail.Formula ns (available ns) e w f n)
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (val : expr s h.1.isSome d env false want e = some i) :
    BoolTail.Formula ns (Scope.resolved s (view h) ns) e w f n ∧ n ≤ d ∧ n ≤ i.size.nodes := by
  induction tree generalizing d want i with
  | test t =>
    obtain ⟨resolved,small,size⟩ := resolveTest t placed sig has same val
    exact ⟨.test resolved,small,size⟩
  | lit =>
    cases d with
    | zero => contradiction
    | succ =>
      rw [expr] at val
      simp only [pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      exact ⟨.lit _ _,Nat.succ_pos _,by simp [leaf,node]⟩
  | neg sp _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,sub,_,_,rfl⟩ := val
      obtain ⟨resolved,small,size⟩ := ih sub
      exact ⟨.neg sp resolved,Nat.succ_le_succ small,by simp [node]; omega⟩
  | group sp body _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at val
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := val
      obtain ⟨resolved,small,size⟩ := ih sub
      exact ⟨.group sp body resolved,Nat.succ_le_succ small,by simp [node]; omega⟩
  | equal sp _ _ il ir | conj sp _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of val
      obtain ⟨lhs,dl,sl⟩ := il l
      obtain ⟨rhs,dr,sr⟩ := ir r
      refine ⟨?_,by omega,by simp [size,node]; omega⟩
      first | exact .equal sp lhs rhs | exact .conj sp lhs rhs

private theorem ArithmeticAt.trace {d} (lim : d ≤ 16)
    (t : Grouped.Trace s (view h) .operand (ρ .num) d e a.marks a.flat a.height) :
    ArithmeticAt s h d ρ e a where
  probeAt seen := t.probeAt (fun p m => (seen p m).2)
  runs loc := by
    obtain ⟨run,flat⟩ := t.runs lim loc
    exact ⟨fun slots _ => run ⟨slots.1,fun p m => (slots.2 p m).2⟩,
      fun {_} op same {_ _ _} slots _ => flat op same ⟨slots.1,fun p m => (slots.2 p m).2⟩⟩
  translate env _ _ := t.translate env.numbers

private theorem ArithmeticAt.probe {d} (t : ArithmeticAt s h d ρ e a) (lim : d ≤ 16) :
    Wrapped.Probe (Fusion.access h ρ) d e a.marks :=
  fun seen => t.probeAt seen (by unfold checkDepth; omega)

private theorem ArithmeticAt.group {d body} (n : ArithmeticAt s h d ρ e a) :
    ArithmeticAt s h (d+1) ρ (.mk (.block (.mk [] e body)) sp) (Series.enclose sp a) where
  probeAt := by
    intro st id depth seen enough
    cases depth with
    | zero => contradiction
    | succ => exact ⟨(n.probeAt seen (by omega)).1,rfl⟩
  runs loc := ⟨Sorted.group_runsIf (P := PlainScope)
    (fun scope => ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩)
    body sp (n.runs loc.group).1,fun _ bad => by contradiction⟩
  translate := by
    intro id Γ cx outer env scope unit plain scalar loc safe saved fuel depth
    obtain all | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    simp only [Series.enclose] at depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,run⟩ := n.translate env scope unit plain scalar loc.group safe (.inl all.tail) j (by omega)
    refine ⟨t,?_⟩
    rw [tr,plain.want]
    change trBlock (j+1) .empty Γ cx [] _ = _
    rw [trBlock.eq_def]
    exact run

open Series (combine cons)
open Scope (Available)
open Capture (at_int)

private theorem ArithmeticAt.pair {d l r u v} {op : _root_.Surface.BinaryOp}
    (kind : op = .add ∨ op = .sub) (lim : d ≤ 16)
    (left : ArithmeticAt s h d ρ l u) (right : ArithmeticAt s h d ρ r v) :
    ArithmeticAt s h (d+1) ρ (.mk (.binary op l r) sp) (combine d op sp l r u v) where
  probeAt := by
    intro st id depth reads enough
    cases depth <;> first | contradiction | exact ⟨rfl,rfl⟩
  runs := by
    intro p loc
    obtain ⟨a,b⟩ := operands loc
    obtain ⟨run,flat⟩ := left.runs a
    have rhs : Lookup.RunIf PlainScope _ _ _ _ _ _ := (right.runs b).1
    cases same : leftChain op l <;> simp only [combine,same,Bool.false_eq_true,↓reduceIte]
    · exact ⟨Wrapped.arithmeticIf Annotated.scope_write sp kind same (left.probe lim) (right.probe lim) run rhs,
        Wrapped.first_flatIf Annotated.scope_write sp kind same (left.probe lim) (right.probe lim) run rhs⟩
    · have more : Lookup.FlatIf PlainScope _ _ _ _ _ _ := Lookup.more_flatIf Annotated.scope_write sp kind same flat rhs
      exact ⟨Lookup.longerIf sp kind same more,more⟩
  translate := by
    intro id Γ cx outer env scope unit plain scalar loc safe saved fuel depth
    simp only [combine] at depth
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands loc
    have hits : Available id cx l u.marks u.flat ∧ Scope.Seen id cx v.marks := by
      cases same : leftChain op l <;> simp only [combine,same,Bool.false_eq_true,↓reduceIte] at saved
      · have both : Scope.Seen id cx u.marks ∧ Scope.Seen id cx v.marks := by
          rcases saved with all | ⟨_,flat⟩
          · exact Wrapped.seen_order all.tail
          · unfold Wrapped.start at flat
            split at flat
            · exact flat.seq
            · exact Wrapped.seen_order flat
        exact ⟨.inl both.1,both.2⟩
      · have both : Scope.Seen id cx (u.flat.thenWrite v.marks) := saved.elim (fun h => h.tail) And.right
        exact ⟨.inr ⟨⟨_,same⟩,both.seq.1⟩,both.seq.2⟩
    obtain ⟨y,rhs⟩ := right.translate env scope unit plain scalar b safe (.inl hits.2) j (by omega)
    rcases kind with rfl | rfl
    · obtain ⟨x,lhs⟩ := left.translate env scope unit plain scalar a safe hits.1 j (by omega)
      refine ⟨Tm.add x y,?_⟩
      rw [tr,plain.want]
      change trBinary (j+2) .empty Γ cx .add l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),at_int j lhs,at_int j rhs]
      rfl
    · obtain ⟨x,lhs⟩ := left.translate env scope unit plain scalar a safe hits.1 (j+1) (by omega)
      refine ⟨Tm.sub x y,?_⟩
      rw [tr,plain.want]
      change trBinary (j+2) .empty Γ cx .sub l r = _
      rw [trBinary]
      simp only [safe _ (within a),safe _ (within b),lhs,Bind.bind,Except.bind,at_int j rhs]
      rfl

/-- Direct execution for either result sort after independent resolution.
The caller supplies the incoming lexical environment and the final reads. -/
private structure InitAt (s : Schema) (h : Header) (ρ : Context) (e : SExpr)
    (a : Series.Info) (j : DualTail.Kind) : Prop where
  run : ∀ {p st id d want}, Syntax.Located p e → PlainScope st →
    Lookup.Slots (Fusion.access h ρ) s (view h) id st a.marks → 6 * a.height ≤ d →
    (want = none ∨ want = some (checkTy j)) → ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := checkTy j,lit,negLit},
        write id (headerKey (view h)) st a.marks.types a.marks.names)
  translate : ∀ {id Γ cx p}, DualTail.Env h ρ Γ cx → PlainScope cx.st → cx.unit = 0 →
    NamedLt.Plain cx.st → Scalar s id cx.st → Syntax.Located p e →
    (∀ q, Inside p q → bvAt cx q = none) → Seen id cx a.marks →
    ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ (target j), tr fuel .empty Γ cx e = .ok ⟨target j,t⟩

private theorem InitAt.num {depth} (t : ArithmeticAt s h depth ρ e a) : InitAt s h ρ e a .num where
  run loc scope slots room ctx := by
    obtain ⟨l,n,run,_⟩ := (t.runs loc).1 slots scope room ctx
    exact ⟨l,n,run⟩
  translate env scope unit plain scalar loc safe seen :=
    t.translate env scope unit plain scalar loc safe (.inl seen)

/-- A resolved line retains the initializer in its incoming context.
Only the suffix can use the new binder, including a shadowing copy. -/
private inductive LineAt (s : Schema) (h : Header) (k : DualTail.Kind) :
    Context → List SStmt → SExpr → Series.Info → Prop where
  | done {ρ e a : _} (last : InitAt s h ρ e a k) : LineAt s h k ρ [] e a
  | step (b : Sequential.Binding) {ρ j ss e u v ann : _} (ok : Annotated.agrees j ann)
      (init : InitAt s h ρ b.value u j)
      (tail : LineAt s h k (push ρ b.binder.text j) ss e v) :
      LineAt s h k ρ (Annotated.stmt b ann :: ss) e (cons u v)

open Annotated (scope_write visit_cons let_value location stmt)
open Sorted (push_access)
variable {d depth : Nat}

private theorem LineAt.visit {k} (ok : LineAt s h k ρ ss e a) {level want}
    (loc : Syntax.SuffixAt level p ss e)
    (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) a.marks)
    (scope : PlainScope st) (ready : Ready s (view h) id st a.marks.types) (fuel : 6 * a.height ≤ d)
    (ctx : want = none ∨ want = some (checkTy k)) :
    ∃ out, (visitAt (d+3) want ss e).run (inScope sc st) =
      .ok ({ty := checkTy k},inScope out (write id (headerKey (view h)) st a.marks.types a.marks.names)) := by
  have inner {t : St} (plain : PlainScope t) (sc) : PlainScope (inScope sc t) :=
    ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩
  induction ok generalizing st sc p with
  | done t =>
    obtain ⟨_,_,run⟩ := t.run loc.nil (inner scope sc) ⟨under ready _,reads⟩ fuel ctx
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ j ss e u v ann matchAnn init _ ih =>
    obtain ⟨l,_,_,_,r⟩ := location (b := b) loc
    have slots : Lookup.Slots (Fusion.access h ρ) s (view h) id (inScope sc st) (u.marks.thenWrite v.marks) :=
      ⟨under ready _,reads⟩
    obtain ⟨before,after⟩ := slots.seq
    simp only [cons] at fuel
    have arg : (ann.map fun _ => checkTy j) = none ∨
        (ann.map fun _ => checkTy j) = some (checkTy j) := by cases ann <;> simp
    obtain ⟨_,_,run⟩ := init.run l (inner scope sc) before (d := d) (by omega) arg
    rw [write_under] at run after
    have fresh : Ready s (view h) id st (v.marks.types ++ u.marks.types) := ready
    have next := (fresh.locals u.marks.names).append.2
    obtain ⟨out,tail⟩ := ih r (sc := (b.binder.text,checkTy j,.none) :: sc)
      (fun a m => push_access (after.2 a m)) (scope_write scope _ _ _ _) next (by omega)
    refine ⟨out,?_⟩
    simp only [cons,Writes.thenWrite,write_append]
    exact visit_cons b scope matchAnn run tail

private theorem LineAt.translate {k} (ok : LineAt s h k ρ ss e a) (env : DualTail.Env h ρ Γ cx)
    (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    {level} (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx a.marks)
    (fuel : Nat) (room : 3 * a.height + 1 ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), trBlock fuel .empty Γ cx ss e = .ok ⟨target k,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done tail =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := tail.translate env scope unit plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b matchAnn init _ ih =>
    simp only [cons] at room
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := location (b := b) loc
    obtain ⟨i,run⟩ := init.translate env scope unit plain scalar (raiseLoc sub l) safe saved.seq.1 d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text _) scope unit plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [stmt,let_value scope unit matchAnn,run,Bind.bind,Except.bind,tail]
    rfl

private theorem LineAt.block {b body} (line : LineAt s h .num ρ (b :: ss) e a) :
    ArithmeticAt s h (depth+1) ρ (.mk (.block (.mk (b :: ss) e body)) sp) (Series.enclose sp a) where
  probeAt := by
    intro st id n seen enough
    cases n <;> first | contradiction | exact ⟨rfl,rfl⟩
  runs := by
    intro p loc
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id fuel want slots plain room ctx
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    simp only [Series.enclose] at room
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
    obtain ⟨here,fresh⟩ := slots.mark
    obtain ⟨_,visited⟩ := line.visit inside (sc := []) fresh.2 plain fresh.1 (d := j) (by omega) ctx
    exact ⟨none,none,(Nested.block_runs (b := body) here ctx visited).1⟩
  translate := by
    intro id Γ cx outer env scope unit plain scalar loc safe saved fuel room
    obtain seen | ⟨⟨_,bad⟩,_⟩ := saved
    case inr => contradiction
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    simp only [Series.enclose] at room
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨x,visited⟩ := line.translate env scope unit plain scalar (loc.span.trans sub)
      inside safe seen.tail j (by omega)
    refine ⟨x,?_⟩
    rw [tr,plain.want]
    exact visited

/-- A Boolean block may be checked either directly or with its sibling's
expectation. Both entries restore the incoming scope. -/
private theorem LineAt.direct {stmt body} (line : LineAt s h .flag ρ (stmt :: ss) e a)
    (loc : Syntax.Located p (.mk (.block (.mk (stmt :: ss) e body)) sp)) :
    BoolTail.ByLookup.DirectIf PlainScope s (CompareGuards.view h) (Fusion.access h ρ) (.mk (.block (.mk (stmt :: ss) e body)) sp)
      (a.marks.mark sp .flag) (a.height+1) := by
  intro st id fuel want slots plain room ctx
  obtain ⟨_,_,_,_,inside⟩ := loc.suffix
  obtain ⟨j,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
  obtain ⟨here,fresh⟩ := slots.mark
  obtain ⟨_,visited⟩ := line.visit inside (sc := []) fresh.2 plain fresh.1 (d := j) (by omega) ctx
  apply fresh_bool_step here (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  exact Nested.pop visited

/-- The checker pops only the local scope. The initializer, suffix and
block root recordings all remain available to the translator. -/
private theorem LineAt.flagBlock {b body} (line : LineAt s h .flag ρ (b :: ss) e a) :
    InitAt s h ρ (.mk (.block (.mk (b :: ss) e body)) sp) (Annotated.enclose .flag sp a) .flag where
  run loc plain slots room ctx := ⟨none,none,(line.direct loc slots plain room ctx).1⟩
  translate := by
    intro id Γ cx outer env scope unit plain scalar loc safe seen fuel room
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    simp only [Annotated.enclose] at room
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨x,visited⟩ := line.translate env scope unit plain scalar (loc.span.trans sub)
      inside safe seen.tail j (by omega)
    refine ⟨x,?_⟩
    rw [tr,plain.want]
    exact visited

/-- Separate span accounting from nominal field resolution. Only the
latter needs the inference result for the current lexical environment.
The index d is the context-probe budget at the arithmetic root. Independent
inference can arrive with less depth when this is a nested comparison.
The trace still charges the actual syntax, including each statement. -/
private structure GroupTree (d : Nat) (ρ : Context) (e : SExpr) (a : Series.Info) : Prop where
  ranges : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks ∧ Fits e.sp a.flat
  derive : ∀ {s : Schema} {h : Header} {env : Env} {want i depth},
    depth ≤ d → Syntax.Placed h.2 → Signature s h → h.2.selfParam.isSome = true →
    env.lookup "self" = (Sequential.locals h []).lookup "self" →
    expr s h.1.isSome depth env false want e = some i →
    ArithmeticAt s h d ρ e a ∧ a.height ≤ i.size.nodes

private theorem GroupTree.pair {d l r u v} (lim : d ≤ 16) {op : _root_.Surface.BinaryOp}
    (kind : op = .add ∨ op = .sub) (left : GroupTree d ρ l u) (right : GroupTree d ρ r v) :
    GroupTree (d+1) ρ (.mk (.binary op l r) sp) (Series.combine d op sp l r u v) where
  ranges := by
    intro p loc
    obtain ⟨a,b⟩ := operands loc
    cases chain : leftChain op l <;> simp only [Series.combine,chain,Bool.false_eq_true,↓reduceIte]
    · have both := Wrapped.fits_order (depth := d) loc (left.ranges a).1 (right.ranges b).1 .number
      refine ⟨both.1,?_⟩
      unfold Wrapped.start
      split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
    · have both := pair_fit loc (left.ranges a).2 (right.ranges b).1 .number
      exact ⟨both.2,LocalTail.drop both.2⟩
  derive := by
    intro s h env want i depth room placed sig has same val
    obtain ⟨depth,rfl⟩ : ∃ m, depth = m+1 := by cases depth <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨_,_,_,_,x,y,_,size,_⟩ := Operands.sizes_of val
    obtain ⟨lhs,sl⟩ := left.derive (Nat.le_of_succ_le_succ room) placed sig has same x
    obtain ⟨rhs,sr⟩ := right.derive (Nat.le_of_succ_le_succ room) placed sig has same y
    exact ⟨.pair kind lim lhs rhs,by simp [Series.combine,size,node]; omega⟩

private def InputAt (d : Nat) (ρ : Context) (e : SExpr) (j : DualTail.Kind) (a : Series.Info) : Prop :=
    (∀ {p}, Syntax.Located p e → Fits e.sp a.marks) ∧
    ∀ {s : Schema} {h : Header} {env : Env} {want i},
      Syntax.Placed h.2 → Signature s h → h.2.selfParam.isSome = true →
      env.lookup "self" = (Sequential.locals h []).lookup "self" →
      expr s h.1.isSome d env false want e = some i →
      InitAt s h ρ e a j ∧ a.height ≤ i.size.nodes

/-- The walk uses one depth for every sibling. Its length contributes
to the syntax charge and to the trace, never to the expression depth. -/
private theorem walk_groups {k d} {pick : Annotated.Picker}
    (ih : ∀ {ρ e j a}, pick ρ e = some (j,a) → InputAt d ρ e j a)
    (safe : ss.all keepsSelf = true) (ok : Annotated.scan pick ρ ss e = some (k,a)) :
    (∀ {level p}, Syntax.SuffixAt level p ss e → Fits p a.marks) ∧
    ∀ {s : Schema} {h : Header} {env : Env} {want i sizes},
      Syntax.Placed h.2 → Signature s h → h.2.selfParam.isSome = true →
      env.lookup "self" = (Sequential.locals h []).lookup "self" →
      scanAt d s h.1.isSome env false want sizes ss e = some i →
      LineAt s h k ρ ss e a ∧
        a.height + (sizes.map (·.nodes)).sum ≤ i.size.nodes := by
  induction ss generalizing ρ a with
  | nil =>
    obtain ⟨ranges,derive⟩ := ih (ρ := ρ) (e := e) ok
    refine ⟨fun loc => widen (ranges loc.nil) (within loc.nil),?_⟩
    intro s h env want i sizes placed sig has same run
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,val,rfl⟩ := run
    obtain ⟨trace,len⟩ := derive placed sig has same val
    exact ⟨.done trace,by simp [node]; omega⟩
  | cons st ss rest =>
    simp only [Annotated.scan] at ok
    split at ok <;> try contradiction
    rename_i x path pat ann rhs stmt
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure] at ok
    obtain ⟨⟨sort,u⟩,l,r⟩ := ok
    split at r <;> try contradiction
    rename_i agree
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at r
    obtain ⟨⟨_,_⟩,next,eq⟩ := r
    cases eq
    obtain ⟨ranges,derive⟩ := ih l
    simp only [List.all_cons,Bool.and_eq_true] at safe
    have ne : x.text ≠ "self" := by simpa [keepsSelf] using safe.1
    let b : Sequential.Binding := ⟨x,path,pat,rhs,stmt⟩
    obtain ⟨fits,step⟩ := rest safe.2 next
    constructor
    · intro level p loc
      obtain ⟨lpos,_,rpos,sep,tail⟩ := Annotated.location (b := b) loc
      exact (ranges lpos).concat (fits tail) (within lpos) rpos sep
    · intro s h env want i sizes placed sig has same run
      obtain ⟨_,j,val,next⟩ := Annotated.scan_step b run
      obtain ⟨head,sl⟩ := derive placed sig has same val
      have keep : ((x.text,j.ty) :: env).lookup "self" = (Sequential.locals h []).lookup "self" := by
        simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne),same]
      obtain ⟨tail,sr⟩ := step placed sig has keep next
      refine ⟨.step b agree head tail,?_⟩
      simp only [Series.cons]
      cases ann <;> simp [node,leaf] at sr <;> omega

/-- A numeric subterm inside a Boolean block gets the actual source
depth of its position, independently of the scanner recursion limit. -/
private theorem simple_input {d n} (lim : d ≤ 16) (ok : numbers (ρ .num) n e = some a) :
    GroupTree d ρ e a := by
  have tree := numbers_sound ok
  refine ⟨fun loc => tree.ranges loc,?_⟩
  intro s h env want i depth room placed sig has same val
  obtain ⟨t,_,bound⟩ := resolveNumbers tree placed sig has same val
  cases d with
  | zero => have := Nat.eq_zero_of_le_zero room; subst depth; contradiction
  | succ => exact ⟨.trace lim (.base (.base (.base (.base (.base (.base t)))))),bound⟩

private theorem GroupTree.input {d depth} (t : GroupTree d ρ e a) (room : depth ≤ d) :
    InputAt depth ρ e .num a := by
  refine ⟨fun loc => (t.ranges loc).1,?_⟩
  intro s h env want i placed sig has same val
  obtain ⟨init,small⟩ := t.derive room placed sig has same val
  exact ⟨.num init,small⟩

private abbrev NumbersAt (d : Nat) (pick : Series.Parse) :=
  ∀ {ρ e a}, pick ρ e = some a → InputAt d ρ e .num a

private theorem local_input {d j} {pick : Series.Parse} (ih : NumbersAt d pick)
    (ok : mixedValue pick ρ e = some (j,a)) : InputAt d ρ e j a := by
  cases j with
  | num => exact ih (numeric_hit.mp ok)
  | flag =>
    unfold mixedValue at ok
    split at ok
    · cases ok
    split at ok <;> try contradiction
    rename_i _ hit
    cases ok
    have tree := value hit
    exact ⟨tree.range,fun _ _ _ _ val => ⟨⟨tree.run,tree.translate⟩,tree.size val⟩⟩

/-- The same induction serves top-level action comparisons and numeric
operands inside Boolean formulas. Each statement sees the incoming
environment. Its suffix gets the extended one at the same source depth. -/
private theorem grouped_core {select : Series.Parse → Annotated.Picker}
    (number : ∀ {pick ρ e a}, select pick ρ e = some (.num,a) → pick ρ e = some a)
    (typed : ∀ {d pick ρ e j a}, d ≤ 16 → NumbersAt d pick →
      select pick ρ e = some (j,a) → InputAt d ρ e j a)
    {d} (lim : d ≤ 16)
    (ok : grouped (selectWalk select) d ρ e = some a) : GroupTree d ρ e a := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    have down : d ≤ 16 := by omega
    rw [grouped] at ok
    dsimp only at ok
    split at ok
    · rename_i old
      cases ok
      exact simple_input lim old
    split at ok <;> try contradiction
    · rename_i ss t body sp _
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,check,u,hit,rfl⟩ := ok
      have safe : ss.all keepsSelf = true := by
        by_cases b : ss.all keepsSelf = true
        · exact b
        · simp [guard,b] at check
      have scan := selectWalk_hit.mp hit
      have walk {m} (room : m ≤ d) :=
        walk_groups (d := m)
          (fun hit => typed (Nat.le_trans room down) (fun h => (ih down h).input room) hit) safe scan
      constructor
      · intro p loc
        obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
        exact ⟨Nested.enclose ((walk (Nat.le_refl d)).1 child) sub lt,
          ⟨by simp [Series.enclose],by simp [Series.enclose,Distinct]⟩,by simp [Series.enclose,LocalRange]⟩
      · intro s h env want i depth room placed sig has same val
        obtain ⟨m,rfl⟩ : ∃ m, depth = m+1 := by cases depth <;> first | contradiction | exact ⟨_,rfl⟩
        have le := Nat.le_of_succ_le_succ room
        cases ss with
        | nil =>
          obtain ⟨_,sub,_,size⟩ := Copy.group_input val
          obtain ⟨tree,bound⟩ := (ih down (number scan)).derive le placed sig has same sub
          exact ⟨tree.group,by simp [Series.enclose]; omega⟩
        | cons st ss =>
          rw [expr] at val
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
          obtain ⟨_,scan,rfl⟩ := val
          obtain ⟨tree,bound⟩ := (walk le).2 (sizes := []) placed sig has same scan
          exact ⟨tree.block,by simp [Series.enclose,node] at bound ⊢; omega⟩
    all_goals
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,left,_,right,rfl⟩ := ok
      apply GroupTree.pair down _ (ih down left) (ih down right)
      simp

private theorem mixed_tree {d} (lim : d ≤ 16)
    (hit : grouped (selectWalk mixedValue) d ρ e = some a) : GroupTree d ρ e a :=
  grouped_core (select := mixedValue) (fun ok => numeric_hit.mp ok)
    (fun _ ih ok => local_input ih ok) lim hit

private theorem numeric_tree (hit : numericScan ρ e a) : GroupTree 15 ρ e a :=
  mixed_tree (d := 15) (by decide) hit

/-- A receiver projection depends on a particular schema and header.
Fix both for the comparison, so either operand can supply the same
probe, checker execution and translation from final reads. -/
private structure OperandAt (s : Schema) (h : Header) (ρ : Context) (e : SExpr)
    (a : Series.Info) : Prop where
  probe : Wrapped.Probe (Fusion.access h ρ) 15 e a.marks
  runs : ∀ {p}, Syntax.Located p e →
    Wrapped.RunIf PlainScope (Fusion.access h ρ) s (view h) e a.marks a.height
  translate : ∀ {id Γ cx outer}, DualTail.Env h ρ Γ cx → PlainScope cx.st →
    cx.unit = 0 → NamedLt.Plain cx.st →
    Scalar s id cx.st → Syntax.Located outer e → (∀ p, Inside outer p → bvAt cx p = none) →
    Seen id cx a.marks → ∀ fuel, 3 * a.height ≤ fuel →
    ∃ t : Tm .empty Γ .int, tr fuel .empty Γ cx e = .ok ⟨.int,t⟩

private theorem OperandAt.number (n : Annotated.Operand ρ e a) : OperandAt s h ρ e a :=
  ⟨n.input.probe,fun loc => n.input.runs loc,fun env => n.value.translate env⟩

private theorem OperandAt.inner (t : ArithmeticAt s h 15 ρ e a) : OperandAt s h ρ e a :=
  ⟨t.probe (by decide),fun loc => (t.runs loc).1,
    fun env scope unit plain scalar loc safe seen =>
      t.translate env scope unit plain scalar loc safe (.inl seen)⟩

private theorem OperandAt.traced
    (t : Grouped.Trace s (view h) .operand (ρ .num) 15 e a.marks a.flat a.height) :
    OperandAt s h ρ e a :=
  .inner (.trace (by decide) t)

private theorem OperandAt.check {l r u v} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (left : OperandAt s h ρ l u)
    (right : OperandAt s h ρ r v) (loc : Syntax.Located p (.mk (.binary op l r) sp)) :
    BoolTail.ByLookup.DirectIf PlainScope s (view h) (Fusion.access h ρ) (.mk (.binary op l r) sp)
      (Series.test sp l r u v).marks (Series.test sp l r u v).height := by
  intro st id d want slots inv fuel ctx
  simp only [Series.test] at fuel
  obtain ⟨a,b⟩ := operands loc
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := Wrapped.check_pairIf (d := d) Annotated.scope_write left.probe
    right.probe (left.runs a) (right.runs b) slots.mark.2 inv (by omega)
  apply fresh_bool_step slots.mark.1 (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  rcases cmp with rfl | rfl <;> simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
  all_goals
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
    rw [binaryValuesAt]
    rfl

private theorem OperandAt.compare {l r u v} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (left : OperandAt s h ρ l u)
    (right : OperandAt s h ρ r v)
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located p (.mk (.binary op l r) sp))
    (safe : ∀ q, Inside p q → bvAt cx q = none)
    (seen : Seen id cx (Series.test sp l r u v).marks)
    (fuel : Nat) (room : 3 * (Series.test sp l r u v).height ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  obtain ⟨a,b⟩ := operands loc
  obtain ⟨hl,hr⟩ := Wrapped.seen_order seen.tail
  exact Sorted.translateComparison (u := u) (v := v) cmp plain loc safe
    (left.translate env scope unit plain scalar a safe hl)
    (right.translate env scope unit plain scalar b safe hr) fuel room

private def Supports (inner : Option Annotated.Picker) : Prop :=
  ∀ {pick}, inner = some pick → ∀ {d ρ e j a}, d ≤ 16 →
    pick ρ e = some (j,a) → InputAt d ρ e j a

private theorem resolveLogic {inner n f d depth env want i} (next : Supports inner) (lim : d ≤ 16)
    (tree : Logic ρ (available (ρ .num)) (scanned inner ρ) (numericScan ρ) e w f n depth)
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (val : expr s h.1.isSome d env false want e = some i) :
    Logic ρ (Scope.resolved s (view h) (ρ .num)) (LineAt s h .flag ρ) (OperandAt s h ρ) e w f n depth ∧ depth ≤ d ∧ n ≤ i.size.nodes := by
  induction tree generalizing d want i with
  | numeric sp cmp left right =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of val
      have room : d ≤ 15 := by omega
      obtain ⟨lhs,sl⟩ := (numeric_tree left).derive room placed sig has same l
      obtain ⟨rhs,sr⟩ := (numeric_tree right).derive room placed sig has same r
      exact ⟨.numeric sp cmp (.inner lhs) (.inner rhs),by omega,by simp [Series.test,size,node]; omega⟩
  | prior old =>
    obtain ⟨t,small,size⟩ := resolveFormula old placed sig has same val
    exact ⟨.prior t,small,size⟩
  | path ref hit =>
    cases d with
    | zero => contradiction
    | succ d =>
      unfold LocalRef.name at val
      simp only [expr,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      exact ⟨.path ref hit,by omega,Nat.le_refl _⟩
  | block sp body line =>
    obtain ⟨pick,chosen,safe,scan⟩ := line
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,run,rfl⟩ := val
      obtain ⟨tree,bound⟩ := (walk_groups (d := d) (next chosen (by omega)) safe scan).2
        (sizes := []) placed sig has same run
      exact ⟨.block sp body tree,by omega,by simp [node] at bound ⊢; omega⟩
  | neg sp _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,sub,_,_,rfl⟩ := val
      obtain ⟨resolved,small,size⟩ := ih (by omega) sub
      exact ⟨.neg sp resolved,Nat.succ_le_succ small,by simp [node]; omega⟩
  | group sp body _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at val
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := val
      obtain ⟨resolved,small,size⟩ := ih (by omega) sub
      exact ⟨.group sp body resolved,Nat.succ_le_succ small,by simp [node]; omega⟩
  | equal sp _ _ il ir | conj sp _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of val
      obtain ⟨lhs,dl,sl⟩ := il (by omega) l
      obtain ⟨rhs,dr,sr⟩ := ir (by omega) r
      refine ⟨?_,by omega,by simp [size,node]; omega⟩
      first | exact .equal sp lhs rhs | exact .conj sp lhs rhs

section
open BoolTail.ByLookup (DirectIf FlatIf stopIf conjunctionIf)
open BoolTail (atBool)
variable {f : Writes} {n probe : Nat} {rule : Scope.Rule}

private theorem Logic.ranges {inner} (next : Supports inner)
    (tree : Logic ρ rule (scanned inner ρ) (numericScan ρ) e w f n probe) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | numeric sp cmp left right =>
    obtain ⟨l,r⟩ := operands loc
    have fits := (Wrapped.fits_order (depth := 15) loc ((numeric_tree left).ranges l).1
      ((numeric_tree right).ranges r).1 .flag).1
    exact ⟨fits,fits⟩
  | prior old => exact old.ranges loc
  | block sp body line =>
    obtain ⟨pick,chosen,safe,scan⟩ := line
    obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
    have fit := (walk_groups (next chosen (Nat.le_refl 16)) safe scan).1 child
    have enclosed := And.intro (Mixed.enclose (mark := .flag) fit.1 sub (.inr lt)) (widen fit sub).2
    exact ⟨enclosed,enclosed⟩
  | path r hit =>
    have a := (FlagTail.Use.path r hit).ranges loc
    exact ⟨a,a⟩
  | @neg e _ _ _ _ sp _ ih =>
    cases e
    have a := (ih loc.unary).1
    have b := loc.tight.unary.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inl loc.unary_start)) (widen a b).2
    exact ⟨fit,fit⟩
  | @group e _ _ _ _ sp _ _ ih =>
    cases e
    have a := (ih loc.group).1
    have b := loc.tight.group.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inr loc.group_end)) (widen a b).2
    exact ⟨fit,fit⟩
  | equal _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (Wrapped.fits_order (depth := 16) loc (il l).1 (ir r).1 .flag).1
    exact ⟨fit,fit⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

private theorem priorProbes (tree : BoolTail.Formula (ρ .num) rule e w f n) :
    LinkTail.Probes (Fusion.access h ρ) e w n := by
  induction tree with
  | group _ _ _ ih =>
    intro st id k d seen small enough
    cases k <;> try contradiction
    cases d <;> try contradiction
    exact ⟨(ih seen (by omega) (by omega)).1,rfl,rfl⟩
  | test cmp =>
    intro st id k d seen small enough
    cases cmp
    cases k <;> cases d <;> first | omega | exact ⟨rfl,rfl,rfl⟩
  | _ =>
    intro st id k d seen small enough
    cases k <;> cases d <;> first | omega | exact ⟨rfl,rfl,rfl⟩

private theorem Logic.probes {lines digits} (tree : Logic ρ rule lines digits e w f n probe) :
    LinkTail.Probes (Fusion.access h ρ) e w probe := by
  induction tree with
  | prior old => exact priorProbes old
  | path r hit =>
    intro st id k d seen small enough
    exact (LinkTail.Formula.path r hit).probe (id := id)
      (fun p m => (seen p m).1) small enough
  | group _ _ _ ih =>
    intro st id k d seen small enough
    cases k <;> try contradiction
    cases d <;> try contradiction
    exact ⟨(ih seen (by omega) (by omega)).1,rfl,rfl⟩
  | _ =>
    intro st id k d seen small enough
    cases k <;> cases d <;> first | omega | exact ⟨rfl,rfl,rfl⟩

private theorem Logic.runs
    (tree : Logic ρ (Scope.resolved s (view h) (ρ .num)) (LineAt s h .flag ρ) (OperandAt s h ρ) e w f n probe)
    (small : probe ≤ 16) (loc : Syntax.Located p e) :
    DirectIf PlainScope s (view h) (Fusion.access h ρ) e w n ∧
      FlatIf PlainScope s (view h) (Fusion.access h ρ) e f n := by
  induction tree generalizing p with
  | numeric sp cmp left right =>
    apply stopIf
    · rcases cmp with rfl | rfl <;> intro tail <;> rw [chain.go.eq_def] <;> rfl
    exact OperandAt.check cmp left right loc
  | prior tree =>
    obtain ⟨direct,flat⟩ := tree.runs small loc
    exact ⟨fun slots _ => direct ⟨slots.1,fun z m => (slots.2 z m).2⟩,
      fun slots _ => flat ⟨slots.1,fun z m => (slots.2 z m).2⟩⟩
  | block _ _ line =>
    exact stopIf (by intro tail; rw [chain.go.eq_def] <;> rfl) (line.direct loc)
  | path r hit =>
    obtain ⟨direct,flat⟩ := (LinkTail.Formula.path (xs := ρ .flag) r hit).runs
      (s := s) (h := view h) small
    exact ⟨fun slots _ => direct ⟨slots.1,fun z m => (slots.2 z m).1⟩,
      fun slots _ => flat ⟨slots.1,fun z m => (slots.2 z m).1⟩⟩
  | neg sp _ ih => exact LinkTail.negIf sp (ih (by omega) loc.unary).1
  | group sp body _ ih =>
    exact LinkTail.groupIf (fun z => ⟨z.cur,z.root,z.subs,z.structs,z.types⟩) sp body
      (fun seen => seen) (ih (by omega) loc.group).1
  | equal sp left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    apply stopIf (by intro tail; rw [chain.go.eq_def] <;> rfl)
    exact LinkTail.equalityIf scope_write sp left.probes right.probes small
      (il (by omega) l).1 (ir (by omega) r).1
  | conj sp _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact conjunctionIf scope_write sp (il (by omega) l).2 (ir (by omega) r).1

private theorem Logic.translate
    (tree : Logic ρ (Scope.resolved s (view h) (ρ .num)) (LineAt s h .flag ρ) (OperandAt s h ρ) e w f n probe)
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w ∨ Seen id cx f) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  induction tree generalizing fuel with
  | numeric sp cmp left right =>
    exact OperandAt.compare cmp left right env scope unit plain scalar ok safe (or_self_iff.mp saved) fuel depth
  | prior old => exact old.translate env.numbers plain scalar ok safe saved fuel depth
  | path r hit =>
    exact (FlagTail.Use.path r hit).translate (env.locals .flag) plain (or_self_iff.mp saved) fuel (by omega)
  | block _ _ line =>
    exact line.flagBlock.translate env scope unit plain scalar ok safe (or_self_iff.mp saved) fuel depth
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,term⟩ := ih ok.unary (.inl (or_self_iff.mp saved).tail) d (by omega)
    refine ⟨Tm.not t,?_⟩
    rw [tr,plain.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,term⟩ := ih ok.group (.inl (or_self_iff.mp saved).tail) d (by omega)
    refine ⟨t,?_⟩
    rw [tr,plain.want]
    simp only [trBlock,term]
  | @equal l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨sl,sr⟩ := Wrapped.seen_order (or_self_iff.mp saved).tail
    obtain ⟨x,lhs⟩ := il left (.inl sl) (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir right (.inl sr) d (by omega)
    refine ⟨Tm.eq x y,?_⟩
    rw [tr,plain.want]
    change trBinary (d+2) .empty Γ cx .eq l r = _
    rw [trBinary]
    simp only [safe _ (within left),safe _ (within right),lhs,Bind.bind,Except.bind,atBool rhs]
    rfl
  | @conj l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨sl,sr⟩ := (saved.elim (fun r => r.tail) (fun r => r)).seq
    obtain ⟨x,lhs⟩ := il left (.inr sl) d (by omega)
    obtain ⟨y,rhs⟩ := ir right (.inl sr) d (by omega)
    refine ⟨Tm.and x y,?_⟩
    rw [tr,plain.want]
    change trBinary (d+2) .empty Γ cx .and l r = _
    rw [trBinary]
    simp only [safe _ (within left),safe _ (within right),atBool lhs,atBool rhs]
    rfl

end

private theorem InitAt.test {probe} (tree : Logic ρ (Scope.resolved s (view h) (ρ .num))
    (LineAt s h .flag ρ) (OperandAt s h ρ) e a.marks a.flat a.height probe) (small : probe ≤ 16) : InitAt s h ρ e a .flag where
  run loc scope slots room ctx :=
    ⟨none,none,((tree.runs small loc).1 slots scope room ctx).1⟩
  translate env scope unit plain scalar loc safe seen :=
    tree.translate env scope unit plain scalar loc safe (.inl seen)

private theorem parse_input {inner fields d j} (next : Supports inner) {pick : Series.Parse} (lim : d ≤ 16)
    (ih : NumbersAt d pick)
    (ok : parseValue inner fields pick ρ e = some (j,a)) : InputAt d ρ e j a := by
  rcases (base_cases ok).symm with ⟨rfl,_,test⟩ | ok
  · refine ⟨fun loc => (test.ranges next loc).1,?_⟩
    intro s h env want i placed sig has same val
    obtain ⟨tree,small,size⟩ := resolveLogic next lim test placed sig has same val
    exact ⟨.test tree (Nat.le_trans small lim),size⟩
  exact local_input ih ok

private theorem base_input {fields d j} {pick : Series.Parse} (lim : d ≤ 16)
    (ih : NumbersAt d pick)
    (ok : baseValue fields pick ρ e = some (j,a)) : InputAt d ρ e j a :=
  parse_input (inner := none) (by intro _ bad; contradiction) lim ih ok

/-- Induction on nested Boolean blocks. The shared statement walk
derives the incoming scope, field resolution and size for each child. -/
private theorem binding_input {paths n d j} {pick : Series.Parse} (lim : d ≤ 16)
    (ih : NumbersAt d pick)
    (ok : bindingValue paths n pick ρ e = some (j,a)) : InputAt d ρ e j a := by
  induction n generalizing d j ρ e a pick with
  | zero => exact base_input (fields := innerTests paths) lim ih ok
  | succ n rest =>
    rw [bindingValue] at ok
    dsimp only at ok
    split at ok
    · rename_i prior
      exact base_input lim ih (prior.trans ok)
    split at ok <;> try contradiction
    rename_i b ss t body sp _
    split at ok <;> try contradiction
    rename_i safe
    split at ok <;> try contradiction
    rename_i u scan
    cases ok
    have walk (m : Nat) (small : m ≤ 16) :=
      walk_groups (d := m) (fun hit => rest (pick := simpleNumber) small (fun ok => (simple_input (n := 16) small ok).input (Nat.le_refl _)) hit) safe scan
    constructor
    · intro p loc
      obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
      have fit := (walk d lim).1 child
      exact ⟨Mixed.enclose fit.1 sub (.inr lt),(widen fit sub).2⟩
    · intro s h env want i placed sig has same val
      cases d with
      | zero => contradiction
      | succ d =>
        rw [expr] at val
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
        obtain ⟨_,run,rfl⟩ := val
        obtain ⟨tree,bound⟩ := (walk d (by omega)).2 (sizes := []) placed sig has same run
        exact ⟨tree.flagBlock,by simp [Annotated.enclose,node] at bound ⊢; omega⟩

/-- The child expression has its own inferred depth. The numeric
scanner can always start with the full budget, even deep in a Boolean
block. Sibling statements do not consume each other's depth. -/
private theorem OperatorMode.numbersAt (mode : OperatorMode) {d} (lim : d ≤ 16) :
    NumbersAt d mode.number := by
  intro ρ e a hit
  cases mode with
  | paths | comparisons =>
    exact (simple_input (n := 16) lim hit).input (Nat.le_refl _)
  | initializers =>
    exact (mixed_tree (Nat.le_refl 16) hit).input lim

/-- Induct on the remaining nonempty block budget. Inside each
operator tree, resolveLogic obtains the actual child depth from inference. -/
private theorem operator_input {mode n d j} {pick : Series.Parse} (lim : d ≤ 16)
    (ih : NumbersAt d pick)
    (ok : operatorValue mode n pick ρ e = some (j,a)) : InputAt d ρ e j a := by
  induction n generalizing d j ρ e a pick with
  | zero => exact base_input (fields := .paths mode.wide) lim ih ok
  | succ n rest =>
    apply parse_input (inner := some (operatorValue mode n mode.number)) (fields := .paths mode.wide) _ lim ih ok
    intro child eq d ρ e j a small hit
    cases eq
    exact rest small (mode.numbersAt small) hit

/-- Reuse the nested induction at the root. This gives both mark
placement and the inferred size bound for the unchanged action charge. -/
private theorem direct_input {j} (hit : directPick ρ e = some (j,a)) :
    InputAt 16 ρ e j a :=
  operator_input (mode := .initializers) (n := 16) (Nat.le_refl _)
    (OperatorMode.initializers.numbersAt (Nat.le_refl _)) hit

private theorem mixed_input {fields d j} {pick : Series.Parse} (lim : d ≤ 16)
    (ih : NumbersAt d pick)
    (ok : lineValue fields pick ρ e = some (j,a)) : InputAt d ρ e j a := by
  cases fields with
  | operators mode n => exact operator_input (mode := mode) (n := n) lim ih ok
  | bindings n paths => exact binding_input (paths := paths) (n := n) lim ih ok
  | locals => exact base_input (fields := .locals) lim ih ok
  | paths wide => exact base_input (fields := .paths wide) lim ih ok
  | receiver f n => exact base_input (fields := .receiver f n) lim ih ok

private theorem grouped_sound {fields d} (lim : d ≤ 16)
    (ok : grouped (mixedWalk fields) d ρ e = some a) : GroupTree d ρ e a :=
  grouped_core (select := lineValue fields) (fun hit => line_num hit)
    (fun small ih hit => mixed_input small ih hit) lim ok

private theorem LocalPair.derive (r : LocalPair) {env want i}
    {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (hit : r.ref.use.text ∈ ρ .num)
    (val : expr s h.1.isSome 16 env false want (r.comparison op) = some i) :
    Scope.Test (ρ .num) (Scope.resolved s (view h) (ρ .num)) (r.comparison op) r.marks 3 ∧
      3 ≤ i.size.nodes := by
  have withPath {w t} (sub : expr s h.1.isSome 15 env false w r.projection = some t) :
      Scope.Test (ρ .num) (Scope.resolved s (view h) (ρ .num)) (r.comparison op) r.marks 3 ∧
      2 ≤ t.size.nodes := by
    obtain ⟨inp,sz⟩ := projection_input placed sig has same sub
    exact ⟨r.test cmp hit hit ⟨inp,by simp [FieldCopy.Base.paths]⟩,sz⟩
  unfold LocalPair.comparison at val
  split at val <;> obtain ⟨_,_,_,_,l,rhs,_,size,_⟩ := Operands.sizes_of val
  · obtain ⟨test,sz⟩ := withPath rhs
    exact ⟨test,by rw [size]; simp [node]; omega⟩
  · obtain ⟨test,sz⟩ := withPath l
    exact ⟨test,by rw [size]; simp [node]; omega⟩

private theorem Computed.field_tree (r : Computed) (ρ : Context) (input : Input s (view h) r.rhs) :
    Scope.Number (Scope.resolved s (view h) (ρ .num)) r.rhs r.right.marks ⟨[],[]⟩ 2 :=
  .field .receiver r.base r.field r.proj ⟨input,by simp [FieldCopy.Base.paths]⟩

private theorem Computed.receiver (r : Computed) (input : Input s (view h) r.rhs) :
    OperandAt s h ρ r.rhs r.right where
  probe := fun _ => ⟨rfl,rfl⟩
  runs loc := fun fresh _ =>
    ((r.field_tree ρ input).runs loc).1 ⟨fresh.1,fun z m => (fresh.2 z m).2⟩
  translate env _ _ plain scalar loc safe seen :=
    (r.field_tree ρ input).translate env.numbers plain scalar loc safe (.inl seen)

private theorem Resolved.run {j d want} (ok : Resolved s h ρ e j a) (loc : Syntax.Located p e)
    (scope : PlainScope st) (slots : Lookup.Slots (Fusion.access h ρ) s (view h) id st a.marks)
    (room : 6 * a.height ≤ d) (ctx : want = none ∨ want = some (checkTy j)) :
    ∃ lit negLit, (exprAt (d+3) e want).run st = .ok ({ty := checkTy j,lit,negLit},
      write id (headerKey (view h)) st a.marks.types a.marks.names) := by
  cases ok with
  | prior old => exact (value old).run loc scope slots room ctx
  | direct _ hit placed sig has same val =>
    exact ((direct_input hit).2 placed sig has same val).1.run loc scope slots room ctx
  | field cmp rev r input =>
    have run := Mixed.numeric_runs (field_tree cmp rev r) (by decide) loc input
    exact ⟨none,none,(run.1 ⟨slots.1,by simp⟩ room ctx).1⟩
  | pair test =>
    have run := (BoolTail.Formula.test test).runs (by decide) loc
    exact ⟨none,none,(run.1 ⟨slots.1,fun z m => (slots.2 z m).2⟩ room ctx).1⟩
  | calculated test small =>
    have run := (BoolTail.Formula.test test).runs small loc
    exact ⟨none,none,(run.1 ⟨slots.1,fun z m => (slots.2 z m).2⟩ room ctx).1⟩
  | arithmetic r left input =>
    exact ⟨none,none,(OperandAt.check (.inl rfl) (.number left) (r.receiver input) loc slots scope room ctx).1⟩
  | innerPair cmp left right =>
    exact ⟨none,none,(OperandAt.check cmp (.inner left) (.inner right) loc slots scope room ctx).1⟩
  | groupedPair cmp left right =>
    exact ⟨none,none,(OperandAt.check cmp (.traced left) (.traced right) loc slots scope room ctx).1⟩
  | sumEqual r left input =>
    exact ⟨none,none,(OperandAt.check (.inr rfl) (.number left) (r.receiver input) loc slots scope room ctx).1⟩
  | swapped r right input =>
    exact ⟨none,none,(OperandAt.check (.inl rfl) (r.receiver input) (.number right) loc slots scope room ctx).1⟩
  | equal r right input =>
    exact ⟨none,none,(OperandAt.check (.inr rfl) (r.receiver input) (.number right) loc slots scope room ctx).1⟩

/-- Anchor equality at the literal. Independent inference supplies
the field lookup on the opposite side in either source order. -/
private theorem field_test {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    {rev : Bool} {r : FieldLt}
    (input : Input s (view h) (comparisonTerm op rev r)) :
    Scope.Test [] (Scope.resolved s (view h) []) (comparisonTerm op rev r) (fieldInfo r).marks 3 := by
  cases rev <;> simp only [comparisonTerm,Bool.false_eq_true,↓reduceIte] at input ⊢
  · have left := (input.split_pair (by intro d; cases d <;> rfl)).1
    exact .compare (rule := Scope.resolved s (view h) []) r.root
      (cmp.imp_right fun eq => ⟨eq,.inr (by exact True.intro)⟩)
      (.field .receiver r.base r.field r.proj ⟨left,by simp [FieldCopy.Base.paths]⟩)
      (.lit r.value r.rhs)
  · have right := (input.split_pair (by intro d; cases d <;> rfl)).2
    exact .compare (rule := Scope.resolved s (view h) []) r.root
      (cmp.imp_right fun eq => ⟨eq,.inl (by exact True.intro)⟩)
      (.lit r.value r.rhs)
      (.field .receiver r.base r.field r.proj ⟨right,by simp [FieldCopy.Base.paths]⟩)

private theorem Resolved.translate {j} (ok : Resolved s h ρ e j a)
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located p e) (safe : ∀ q, Inside p q → bvAt cx q = none)
    (seen : Seen id cx a.marks) (fuel : Nat) (room : 3 * a.height ≤ fuel) :
    ∃ t : Tm .empty Γ (target j), tr fuel .empty Γ cx e = .ok ⟨target j,t⟩ := by
  cases ok with
  | prior old => exact (value old).translate env scope unit plain scalar loc safe seen fuel room
  | direct _ hit placed sig has same val =>
    exact ((direct_input hit).2 placed sig has same val).1.translate env scope unit plain scalar loc safe seen fuel room
  | field cmp _ _ input =>
    exact (field_test cmp input).translate env.base plain scalar loc safe seen fuel room
  | pair test =>
    exact test.translate env.numbers plain scalar loc safe seen fuel room
  | calculated test small =>
    exact test.translate env.numbers plain scalar loc safe seen fuel room
  | arithmetic r left input =>
    exact OperandAt.compare (.inl rfl) (.number left) (r.receiver input)
      env scope unit plain scalar loc safe seen fuel room
  | innerPair cmp left right =>
    exact OperandAt.compare cmp (.inner left) (.inner right)
      env scope unit plain scalar loc safe seen fuel room
  | groupedPair cmp left right =>
    exact OperandAt.compare cmp (.traced left) (.traced right)
      env scope unit plain scalar loc safe seen fuel room
  | sumEqual r left input =>
    exact OperandAt.compare (.inr rfl) (.number left) (r.receiver input)
      env scope unit plain scalar loc safe seen fuel room
  | swapped r right input =>
    exact OperandAt.compare (.inl rfl) (r.receiver input) (.number right)
      env scope unit plain scalar loc safe seen fuel room
  | equal r right input =>
    exact OperandAt.compare (.inr rfl) (r.receiver input) (.number right)
      env scope unit plain scalar loc safe seen fuel room

private theorem resolve {j env want i} (ok : initializer ρ e = some (j,a))
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (val : expr s h.1.isSome 16 env false want e = some i) :
    Resolved s h ρ e j a ∧ a.height ≤ i.size.nodes := by
  rcases (initial_cases ok).symm with ⟨miss,hit⟩ | ok
  · exact ⟨.direct miss hit placed sig has same val,((direct_input hit).2 placed sig has same val).2⟩
  rcases (choices ok).symm with ⟨_,op,l,r,sp,u,v,cmp,rfl,rfl,rfl,x,y⟩ | ok
  · obtain ⟨_,_,_,_,lhs,rhs,_,size,_⟩ := Operands.sizes_of val
    obtain ⟨left,sl⟩ := (grouped_sound (by decide) x).derive (Nat.le_refl 15) placed sig has same lhs
    obtain ⟨right,sr⟩ := (grouped_sound (by decide) y).derive (Nat.le_refl 15) placed sig has same rhs
    exact ⟨.innerPair cmp left right,by simp [Series.test,size,node]; omega⟩
  rcases (routes ok).symm with ⟨_,_,rfl,rfl,test⟩ | ok
  · obtain ⟨tree,small,size⟩ := resolveTest test placed sig has same val
    exact ⟨.calculated tree small,size⟩
  rcases (selected ok).symm with ⟨r,u,op,num,rfl,cmp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | old
  · unfold Computed.arithmeticTerm at val
    obtain ⟨_,_,_,_,l,rhs,_,size,_⟩ := Operands.sizes_of val
    obtain ⟨inp,sz⟩ := projection_input placed sig has same rhs
    have hs := num.value.size l
    refine ⟨?_,by simp [Computed.info,Series.test,Computed.right,size,node]; omega⟩
    rcases cmp with rfl | rfl
    · exact .arithmetic r num inp
    · exact .sumEqual r num inp
  · unfold Computed.receiverTerm at val
    obtain ⟨_,_,_,_,l,rhs,_,size,_⟩ := Operands.sizes_of val
    obtain ⟨inp,sz⟩ := projection_input placed sig has same l
    have hs := num.value.size rhs
    refine ⟨?_,by simp [Computed.swappedInfo,Series.test,Computed.right,size,node]; omega⟩
    rcases cmp with rfl | rfl
    · exact .swapped r num inp
    · exact .equal r num inp
  rcases (picked old).symm with ⟨op,r,cmp,hit,rfl,rfl,rfl⟩ | lit
  · obtain ⟨test,sz⟩ := r.derive cmp placed sig has same hit val
    exact ⟨.pair test,sz⟩
  rcases chosen lit with old | ⟨op,rev,r,cmp,rfl,rfl,rfl⟩
  · exact ⟨.prior old,(value old).size val⟩
  obtain ⟨inp,sz⟩ := field_input placed sig has same val
  exact ⟨.field cmp rev r inp,sz⟩

private theorem initial_range {j} (ok : initializer ρ e = some (j,a))
    (loc : Syntax.Located p e) : Fits e.sp a.marks := by
  rcases (initial_cases ok).symm with ⟨_,hit⟩ | ok
  · exact (direct_input hit).1 loc
  rcases (choices ok).symm with ⟨_,op,l,r,sp,u,v,cmp,rfl,rfl,rfl,x,y⟩ | ok
  · obtain ⟨a,b⟩ := operands loc
    exact (Wrapped.fits_order (depth := 15) loc ((grouped_sound (by decide) x).ranges a).1
      ((grouped_sound (by decide) y).ranges b).1 .flag).1
  rcases (routes ok).symm with ⟨_,_,rfl,rfl,test⟩ | ok
  · exact test.ranges loc
  rcases (selected ok).symm with ⟨r,u,op,num,rfl,cmp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | old
  · unfold Computed.arithmeticTerm at loc
    obtain ⟨a,b⟩ := operands loc
    have field := Scope.Number.field (rule := Scope.syntaxRule) .receiver r.base r.field r.proj trivial
    exact (Wrapped.fits_order (depth := 15) loc (num.value.range a) (field.ranges b).1 .flag).1
  · unfold Computed.receiverTerm at loc
    obtain ⟨a,b⟩ := operands loc
    have field := Scope.Number.field (rule := Scope.syntaxRule) .receiver r.base r.field r.proj trivial
    exact (Wrapped.fits_order (depth := 15) loc (field.ranges a).1 (num.value.range b) .flag).1
  rcases (picked old).symm with ⟨op,r,cmp,hit,rfl,rfl,rfl⟩ | lit
  · exact (r.test (rule := Scope.syntaxRule) cmp hit trivial trivial).ranges loc
  rcases chosen lit with old | ⟨op,rev,r,cmp,rfl,rfl,rfl⟩
  · exact (value old).range loc
  exact ⟨(Mixed.numeric_positions (field_tree cmp rev r) loc).1,by simp [fieldInfo,LocalRange]⟩

private theorem receiver_slot {base f proj}
    (ok : Resolved s h ρ (receiverField base f proj) .num a)
    (scalar : Scalar s id st) :
    st.types[id]? = some ⟨s.state,.struct [⟨f.text,.int⟩]⟩ := by
  unfold receiverField at ok
  generalize eq : Expr.mk _ proj = e at ok
  cases ok <;> try contradiction
  case prior hit => cases eq; contradiction
  case direct =>
    rename_i val _ _
    cases eq
    rw [expr] at val
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
    obtain ⟨_,_,_,_,_,lookup,_⟩ := val
    obtain ⟨label,fields,slot⟩ := scalar.layout
    rw [fields,List.lookup_cons] at lookup
    split at lookup
    · rename_i eq
      rw [beq_iff_eq.mp eq]
      exact slot
    · contradiction

private theorem wrap_range {base gs}
    (loc : Syntax.Located p (wrapSelf base gs)) :
    Range (wrapSelf base gs).sp (wrapTypes base gs) := by
  induction gs generalizing p with
  | nil => exact ⟨List.forall_mem_singleton.mpr loc.tight.span,List.pairwise_singleton _ _⟩
  | cons bg gs ih =>
    obtain ⟨b,g⟩ := bg
    rw [wrapSelf] at loc
    have sub := ih loc.tight.group
    rw [wrapSelf,wrapTypes]
    cases eq : wrapSelf base gs with
    | mk k q =>
      rw [eq] at loc sub
      exact Mixed.enclose sub loc.tight.group.span (.inr loc.group_end)

private theorem group_fits {base body group gs f proj}
    (loc : Syntax.Located p (wrappedField base body group gs f proj)) :
    Fits proj (wrappedMarks base group gs proj) := by
  obtain ⟨inner,lt⟩ := loc.tight.projection
  exact ⟨Mixed.enclose (wrap_range (gs := (body,group)::gs) inner)
    inner.span (.inr lt), by simp [wrappedMarks,LocalRange]⟩

private theorem copy_keep {base ps} (ok : receiverLocals base ss = some ps) :
    receiverCopies base ρ ss = some ⟨ps,[]⟩ := by
  induction ss generalizing ρ ps with
  | nil => simp [receiverLocals] at ok; subst ps; rfl
  | cons st ss ih =>
    rw [receiverLocals.eq_def] at ok
    split at ok <;> try contradiction
    rename_i shape
    cases shape
    split at ok <;> try contradiction
    rename_i good
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,rest,rfl⟩ := ok
    have literal (n : Int) (p : Span) : Annotated.typedPick 16 ρ (.mk (.int n) p) =
        some (.num,Series.atom ⟨[(p,.number)],[]⟩) := rfl
    rw [receiverCopies]
    simp [good,literal,Series.atom,ih rest,Writes.thenWrite]

private theorem group_keep {base} (ok : receiverCopies base ρ ss = some w) :
    receiverGroups base ρ ss = some (w,0) := by
  induction ss generalizing ρ w with
  | nil => simp [receiverCopies] at ok; subst w; rfl
  | cons st ss ih =>
    rw [receiverCopies.eq_def] at ok
    split at ok <;> try contradiction
    rename_i shape
    cases shape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i pick
    split at ok <;> try contradiction
    rename_i small
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,rest,rfl⟩ := ok
    unfold receiverGroups at ih ⊢
    rw [scanGroups]
    simp [checkedPrefixPick,prefixPick,good,pick,small,Nat.sub_eq_zero_of_le small,ih rest]

private theorem extend_groups {ops base extra} (ok : scanGroups ops false none base ρ ss = some (w,extra)) :
    receiverGroups base ρ ss = some (w,extra) := by
  unfold receiverGroups
  induction ss generalizing ρ w extra with
  | nil => exact ok
  | cons st ss ih =>
    rw [scanGroups.eq_def] at ok
    split at ok <;> try contradiction
    rename_i x lhs pat ann rhs pos tail shape
    cases shape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i pick
    split at ok <;> try contradiction
    rename_i small
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨_,_⟩,rest,eq⟩ := ok
    cases eq
    rename_i u _ _
    simp only [eligiblePrefix,Option.any,Bool.or_false] at small
    have wider : u.height ≤ 1 ∨ (u.height ≤ 16 ∧ permits .trees rhs) :=
      small.imp_right fun h => ⟨h.1,permits_tree h.2⟩
    rw [scanGroups]
    change checkedPrefixPick .trees false none _ _ = _ at pick
    simp only [eligiblePrefix,ite_true,pick,Option.any,Bool.or_false,wider,ih rest]
    rw [ite_eq_left good]
    rfl

/-- Admitting Boolean locals keeps the exact old arithmetic tree,
including its flattened visits. -/
private theorem enclosed_extend {d f enabled} (hit : enclosed innerWalk enabled f d ρ e = some a) :
    enclosed (selectWalk mixedValue) true f d ρ e = some a := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    rw [enclosed] at hit ⊢
    dsimp only at hit ⊢
    by_cases labels : sameFields f.text 16 e = true
    · simpa only [ite_eq_left labels] using hit
    rw [ite_eq_right labels] at hit ⊢
    split at hit <;> try contradiction
    · obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Option.map_eq_some_iff.mpr ⟨_,ih sub,rfl⟩
    · split at hit <;> try contradiction
      rename_i yes
      have safe := (Bool.and_eq_true_iff.mp yes).2
      obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨rfl,safe⟩)]
      exact Option.map_eq_some_iff.mpr ⟨_,mixed_keep (fun h => ih h) sub,rfl⟩
    all_goals
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit ⊢
      obtain ⟨u,l,v,r,rfl⟩ := hit
      exact ⟨u,ih l,v,ih r,rfl⟩

private theorem scoped_extend {f wrap ops} (old : ArithmeticRoots.walk ops = innerWalk)
    (hit : scopedPick ops wrap (some f) ρ e = some (.num,a)) :
    scopedPick .mixedBindings true (some f) ρ e = some (.num,a) := by
  cases wrap
  · simp only [scopedPick] at hit ⊢
    rw [hit]
  · simp only [scopedPick] at hit ⊢
    split at hit
    · exact hit
    obtain ⟨_,sub,eq⟩ := Option.map_eq_some_iff.mp hit
    rw [old] at sub
    exact Option.map_eq_some_iff.mpr ⟨_,enclosed_extend sub,eq⟩

private theorem eligible_extend {f wrap ops} (hit : eligiblePrefix ops (some f) ρ e wrap) :
    eligiblePrefix .negated (some f) ρ e true := by
  cases wrap <;> simp only [eligiblePrefix,Bool.or_eq_true] at hit ⊢
  · exact .inl (hit.imp_left permits_tree)
  · exact hit.imp_left fun h => h.imp_left permits_tree

private theorem keep_testedPick {f}
    (hit : scopedPick .mixedBindings true (some f) ρ e = some (.num,a)) :
    testedPick f ρ e = some (.num,a) := by
  unfold testedPick
  exact extendPick_keep hit

private theorem enclosed_keep {base extra wrap ops} (f : Ident)
    (keep : ∀ {ρ e a}, checkedPrefixPick ops wrap (some f) ρ e = some (.num,a) →
      testedPick f ρ e = some (.num,a))
    (ok : scanGroups ops wrap (some f) base ρ ss = some (w,extra)) :
    receiverNumbers f base ρ ss = some (w,extra) := by
  unfold receiverNumbers
  induction ss generalizing ρ w extra with
  | nil => exact ok
  | cons st ss ih =>
    rw [scanGroups.eq_def] at ok
    split at ok <;> try contradiction
    rename_i x lhs pat ann rhs pos tail shape
    cases shape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i pick
    split at ok <;> try contradiction
    rename_i small
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨_,_⟩,rest,eq⟩ := ok
    cases eq
    rename_i u _ _
    have wider := small.imp_right fun h => And.intro h.1 (eligible_extend h.2)
    rw [scanGroups]
    have wide := extendPick_keep (extra := fun ctx e =>
      (enclosed (selectWalk (negatedValue f)) true f 16 ctx e).map (Prod.mk .num)) (keep pick)
    simp only [checkedPrefixPick,wide,ih rest]
    rw [ite_eq_left good,ite_eq_left wider]
    rfl

private theorem field_keep {base extra} (f : Ident) (ok : receiverGroups base ρ ss = some (w,extra)) :
    receiverNumbers f base ρ ss = some (w,extra) := by
  unfold receiverGroups at ok
  apply enclosed_keep (ops := .trees) (wrap := false) f
    (fun h => keep_testedPick (scoped_extend (ops := .trees) (wrap := false) rfl h))
  induction ss generalizing ρ w extra with
  | nil => exact ok
  | cons st ss ih =>
    rw [scanGroups.eq_def] at ok
    split at ok <;> try contradiction
    rename_i x lhs pat ann rhs pos tail shape
    cases shape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i pick
    split at ok <;> try contradiction
    rename_i small
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨_,_⟩,rest,eq⟩ := ok
    cases eq
    rename_i u _ _
    simp only [eligiblePrefix,Option.any,Bool.or_false] at small
    have wider : u.height ≤ 1 ∨ (u.height ≤ 16 ∧
        (permits .trees rhs || sameFields f.text 16 rhs)) :=
      small.imp_right fun h => ⟨h.1,Bool.or_eq_true_iff.mpr (.inl h.2)⟩
    change Annotated.typedPick 16 _ _ = _ at pick
    rw [scanGroups]
    simp only [checkedPrefixPick,eligiblePrefix,prefixPick,pick,Option.any,ite_true,wider,ih rest]
    rw [ite_eq_left good]
    rfl

private theorem numeric_size {method ns flat n d env want i}
    (tree : Scope.Number (available ns) e w flat n)
    (val : expr s method d env false want e = some i) : n ≤ i.size.nodes := by
  induction tree generalizing d want i with
  | use ref hit =>
    cases d with
    | zero => contradiction
    | succ d =>
      unfold LocalRef.name at val
      simp only [expr,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      exact Nat.le_refl _
  | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      simp [node,leaf]
  | field ref base f sp hit =>
    change ref = .receiver at hit
    subst ref
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := by
      match d with
      | 0 | 1 => simp [expr] at val
      | j+2 => exact ⟨j,rfl⟩
    change expr _ _ _ _ _ _ (.mk (.field (.mk .selfValue _) _) _) = _ at val
    simp only [expr,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
    obtain ⟨_,⟨_,_,rfl⟩,_,_,_,_,rfl⟩ := val
    exact Nat.le_refl 2
  | pair sp arith chain _ _ il ir | more sp arith chain _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of val
      have sl := il l
      have sr := ir r
      simp [size,node]
      omega

/-- The outer projection already supplies a field lookup from independent
inference. Replay the lookup only at receiver leaves with the same label.
Each occurrence keeps its own spans and therefore its own writes. -/
private theorem project_again {base f proj}
    (ok : Resolved s h ρ (receiverField base f proj) .num a)
    (b : Span) (g : Ident) (q : Span) (label : g.text = f.text) :
    Input s (view h) (receiverField b g q) := by
  unfold receiverField at ok
  generalize eq : Expr.mk _ proj = e at ok
  cases ok <;> try contradiction
  case prior hit => cases eq; contradiction
  case direct =>
    rename_i placed sig has same val _ _
    cases eq
    rw [expr] at val
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
    obtain ⟨_,_,_,_,sort,lookup,_⟩ := val
    have run : expr s h.1.isSome 16 (Sequential.locals h []) false none
        (receiverField b g q) = some ⟨sort,node [leaf]⟩ := by
      simp [receiverField,expr,Sequential.locals,formalNames,has,label,lookup,guard,
        show (SortTy.state == SortTy.state) = true from rfl]
    exact (projection_input (d := 14) placed sig has rfl run).1

private theorem project_tree {ns flat n d base f proj δ}
    (tree : Scope.Number (available ns) e w flat n)
    (labels : sameFields f.text d e)
    (ok : Resolved s h δ (receiverField base f proj) .num a) :
    Scope.Number (Scope.resolved s (view h) ns) e w flat n := by
  induction tree generalizing d with
  | use r hit => exact .use r hit
  | lit => exact .lit _ _
  | negative => exact .negative _ _ _
  | field ref b g q hit =>
    change ref = .receiver at hit
    subst ref
    cases d with
    | zero => contradiction
    | succ =>
      exact .field .receiver b g q ⟨project_again ok b g q (by simpa [sameFields] using labels),
        by simp [FieldCopy.Base.paths]⟩
  | pair sp arith chain _ _ il ir | more sp arith chain _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ =>
      simp only [sameFields,Bool.and_eq_true] at labels
      first
      | exact .pair sp arith chain (il labels.1) (ir labels.2)
      | exact .more sp arith chain (il labels.1) (ir labels.2)

private structure PrefixValue (f : Ident) (ρ : Context) (e : SExpr) (a : Series.Info) (kind : DualTail.Kind) : Prop where
  size : Series.FitsSize e a
  range : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks
  resolve : ∀ {s h δ base proj u}, Resolved s h δ (receiverField base f proj) .num u →
    InitAt s h ρ e a kind

private theorem prefix_value {f} (pick : prefixPick (some f) ρ e = some (.num,a)) :
    PrefixValue f ρ e a .num := by
  simp only [prefixPick] at pick
  split at pick
  · rename_i prior
    cases pick
    have t := value prior
    exact ⟨t.size,t.range,fun _ => ⟨fun loc => t.run loc,fun env => t.translate env⟩⟩
  · split at pick <;> try contradiction
    rename_i labels
    obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp pick
    cases eq
    have tree := numbers_sound hit
    refine ⟨fun val => numeric_size tree val,fun loc => (tree.ranges loc).1,?_⟩
    intro s h δ base proj u ok
    have t := project_tree tree labels ok
    exact InitAt.num (depth := 16) (.trace (by decide) (.base (.base (.base (.base (.base (.base t)))))))

/-- Grouped arithmetic preserves size and both write orders before
resolution. Independent field selection then supplies actual execution. -/
private structure Enclosed (f : Ident) (d : Nat) (ρ : Context) (e : SExpr) (a : Series.Info) : Prop where
  size : Series.FitsSize e a
  ranges : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks ∧ Fits e.sp a.flat
  resolve : ∀ {s h δ base proj u}, Resolved s h δ (receiverField base f proj) .num u →
    ArithmeticAt s h d ρ e a

private theorem Enclosed.pair {f d l r u v} (lim : d ≤ 16) {op : _root_.Surface.BinaryOp}
    (kind : op = .add ∨ op = .sub) (left : Enclosed f d ρ l u) (right : Enclosed f d ρ r v) :
    Enclosed f (d+1) ρ (.mk (.binary op l r) sp) (Series.combine d op sp l r u v) where
  size := by
    intro s m depth env want i val
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,x,y,_,size,_⟩ := Operands.sizes_of val
      have sl := left.size x
      have sr := right.size y
      simp [Series.combine,size,node]
      omega
  ranges := by
    intro p loc
    obtain ⟨a,b⟩ := operands loc
    cases chain : leftChain op l <;> simp only [Series.combine,chain,Bool.false_eq_true,↓reduceIte]
    · have both := Wrapped.fits_order (depth := d) loc (left.ranges a).1 (right.ranges b).1 .number
      refine ⟨both.1,?_⟩
      unfold Wrapped.start
      split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
    · have both := pair_fit loc (left.ranges a).2 (right.ranges b).1 .number
      exact ⟨both.2,LocalTail.drop both.2⟩
  resolve ok := .pair kind lim (left.resolve ok) (right.resolve ok)

private theorem Enclosed.group {f d body} (child : Enclosed f d ρ e a) :
    Enclosed f (d+1) ρ (.mk (.block (.mk [] e body)) sp) (Series.enclose sp a) where
  size := by
    intro s m depth env want i val
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,sub,_,size⟩ := Copy.group_input val
      have bound := child.size sub
      simp only [Series.enclose]
      omega
  ranges := by
    intro p loc
    cases e
    have sub := loc.tight.group.span
    have fit := (child.ranges loc.group).1
    exact ⟨⟨Mixed.enclose fit.1 sub (.inr loc.group_end),(widen fit sub).2⟩,
      ⟨by simp [Series.enclose],by simp [Series.enclose,Distinct]⟩,by simp [Series.enclose,LocalRange]⟩
  resolve ok := (child.resolve ok).group

/-- Statements add to the source size and the translation charge. Siblings
share the same expression budget. Resolve the receiver once, after the
source-only size and span checks, to obtain the executable binding walk. -/
private structure EnclosedLine (f : Ident) (ρ : Context) (ss : List SStmt)
    (e : SExpr) (a : Series.Info) : Prop where
  size : ∀ {s m depth env want sizes i},
    scanAt depth s m env false want sizes ss e = some i →
      a.height + (sizes.map (·.nodes)).sum ≤ i.size.nodes
  ranges : ∀ {level p}, Syntax.SuffixAt level p ss e → Fits p a.marks
  resolve : ∀ {s h δ base proj u}, Resolved s h δ (receiverField base f proj) .num u →
    LineAt s h .num ρ ss e a

/-- Initializers use the incoming environment. Numeric subtrees inherit
the smaller structural budget, while Boolean values use the typed picker. -/
private theorem mixed_prefix {f d j} {pick : Series.Parse}
    (child : ∀ {ρ e a}, pick ρ e = some a → Enclosed f d ρ e a)
    (hit : mixedValue pick ρ e = some (j,a)) : PrefixValue f ρ e a j := by
  cases j with
  | num =>
    have tree := child (numeric_hit.mp hit)
    exact ⟨tree.size,fun loc => (tree.ranges loc).1,fun ok => .num (tree.resolve ok)⟩
  | flag =>
    unfold mixedValue at hit
    split at hit
    · cases hit
    split at hit <;> try contradiction
    rename_i _ ok
    cases hit
    have tree := value ok
    exact ⟨tree.size,tree.range,fun _ => ⟨tree.run,tree.translate⟩⟩

/-- Retain the resolved comparison until its enclosing operator is known.
The expression height pays for translation. The separate probe depth
bounds the checker's context traversal. -/
private structure Comparison (f : Ident) (ρ : Context) (e : SExpr) (a : Series.Info) : Prop where
  size : Series.FitsSize e a
  range : ∀ {p}, Syntax.Located p e → Fits e.sp a.marks
  resolve : ∀ {s h δ base proj u}, Resolved s h δ (receiverField base f proj) .num u →
    Logic ρ (Scope.resolved s (view h) (ρ .num)) (LineAt s h .flag ρ)
      (OperandAt s h ρ) e a.marks a.marks a.height 1

private theorem fieldTest_value {f j} (hit : fieldTest f ρ e = some (j,a)) :
    j = .flag ∧ Comparison f ρ e a := by
  unfold fieldTest at hit
  split at hit <;> try contradiction
  rename_i op l r root
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨_,check,u,left,v,right,eq⟩ := hit
  cases eq
  have valid : comparisonOp op ∧ sameFields f.text 16 l ∧ sameFields f.text 16 r := by
    simp [guard,Bool.and_eq_true] at check
    exact check
  have cmp : op = .lt ∨ op = .eq := by
    have kind := valid.1
    cases op <;> simp [comparisonOp] at kind ⊢
  have lhs := numbers_sound left
  have rhs := numbers_sound right
  refine ⟨rfl,?_,?_,?_⟩
  · intro s m d env want i val
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,x,y,_,size,_⟩ := Operands.sizes_of val
      have sl := numeric_size lhs x
      have sr := numeric_size rhs y
      simp [Series.test,size,node]
      omega
  · intro p loc
    obtain ⟨x,y⟩ := operands loc
    exact (Wrapped.fits_order (depth := 15) loc (lhs.ranges x).1 (rhs.ranges y).1 .flag).1
  · intro s h δ base proj info ok
    have ltree := project_tree lhs valid.2.1 ok
    have rtree := project_tree rhs valid.2.2 ok
    have x : OperandAt s h ρ l u :=
      .traced (.base (.base (.base (.base (.base (.base ltree))))))
    have y : OperandAt s h ρ r v :=
      .traced (.base (.base (.base (.base (.base (.base rtree))))))
    exact .numeric root cmp x y

private theorem Comparison.direct {f} (t : Comparison f ρ e a) :
    PrefixValue f ρ e a .flag := by
  refine ⟨t.size,t.range,?_⟩
  intro s h δ base proj u ok
  have tree := t.resolve ok
  exact ⟨fun loc scope slots room ctx =>
    ⟨none,none,((tree.runs (by decide) loc).1 slots scope room ctx).1⟩,
    fun env scope unit plain scalar loc safe seen =>
      tree.translate env scope unit plain scalar loc safe (.inl seen)⟩

private theorem Comparison.neg {f} (t : Comparison f ρ e a) (sp : Span) :
    PrefixValue f ρ (.mk (.unary .not e) sp) (notInfo sp a) .flag := by
  constructor
  · intro s m d env want i val
    cases d with
    | zero => contradiction
    | succ =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,sub,_,_,rfl⟩ := val
      have size := t.size sub
      simp [notInfo,node]
      omega
  · intro p loc
    cases e
    have fit := t.range loc.unary
    have sub := loc.tight.unary.span
    exact ⟨Mixed.enclose fit.1 sub (.inl loc.unary_start),(widen fit sub).2⟩
  · intro s h δ base proj u ok
    exact InitAt.test (probe := 2) (.neg sp (t.resolve ok)) (by decide)

private def PrefixPicker (f : Ident) (select : Series.Parse → Annotated.Picker) : Prop :=
  ∀ {d j} {pick : Series.Parse}, (∀ {ρ e a}, pick ρ e = some a → Enclosed f d ρ e a) →
    ∀ {ρ e a}, select pick ρ e = some (j,a) → PrefixValue f ρ e a j

private theorem tested_prefix (f : Ident) : PrefixPicker f (testedValue f) := by
  intro d j pick child ρ e a hit
  unfold testedValue extendPick at hit
  split at hit
  · rename_i prior
    cases hit
    exact mixed_prefix child prior
  · obtain ⟨rfl,test⟩ := fieldTest_value hit
    exact test.direct

private theorem negated_prefix (f : Ident) : PrefixPicker f (negatedValue f) := by
  intro d j pick child ρ e a hit
  unfold negatedValue extendPick at hit
  split at hit
  · rename_i prior
    cases hit
    exact tested_prefix f child prior
  · dsimp only at hit
    split at hit <;> try contradiction
    obtain ⟨⟨_,_⟩,sub,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact (fieldTest_value sub).2.neg _

private theorem enclosed_line {f} {pick : Annotated.Picker}
    (child : ∀ {ρ e a j}, pick ρ e = some (j,a) → PrefixValue f ρ e a j)
    (ok : Annotated.scan pick ρ ss e = some (.num,a)) : EnclosedLine f ρ ss e a := by
  induction ss generalizing ρ a with
  | nil =>
    have tail := child (ρ := ρ) (e := e) ok
    refine ⟨?_,fun loc => widen (tail.range loc.nil) (within loc.nil),
      fun field => .done (tail.resolve field)⟩
    intro s m depth env want sizes i run
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,val,rfl⟩ := run
    have bound := tail.size val
    simp [node]
    omega
  | cons st ss ih =>
    simp only [Annotated.scan] at ok
    split at ok <;> try contradiction
    rename_i x path pat ann rhs pos
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure] at ok
    obtain ⟨⟨sort,u⟩,l,r⟩ := ok
    split at r <;> try contradiction
    rename_i agree
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at r
    obtain ⟨⟨_,_⟩,next,eq⟩ := r
    cases eq
    let b : Sequential.Binding := ⟨x,path,pat,rhs,pos⟩
    have head := child l
    have tail := ih next
    refine ⟨?_,?_,fun field => .step b agree (head.resolve field) (tail.resolve field)⟩
    · intro s m depth env want sizes i run
      obtain ⟨_,_,val,next⟩ := Annotated.scan_step b run
      have left := head.size val
      have right := tail.size next
      simp only [Series.cons]
      cases ann <;> simp [node,leaf] at right <;> omega
    · intro level p loc
      obtain ⟨lpos,_,rpos,sep,rest⟩ := Annotated.location (b := b) loc
      exact (head.range lpos).concat (tail.ranges rest) (within lpos) rpos sep

private theorem EnclosedLine.block {f d b body} (line : EnclosedLine f ρ (b::ss) e a) :
    Enclosed f (d+1) ρ (.mk (.block (.mk (b::ss) e body)) sp) (Series.enclose sp a) where
  size := by
    intro s m depth env want i val
    cases depth with
    | zero => contradiction
    | succ =>
      rw [expr] at val
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,scan,rfl⟩ := val
      have bound := line.size (sizes := []) scan
      simp [Series.enclose,node] at bound ⊢
      omega
  ranges := by
    intro p loc
    obtain ⟨_,_,sub,lt,child⟩ := loc.suffix
    exact ⟨Nested.enclose (line.ranges child) sub lt,
      ⟨by simp [Series.enclose],by simp [Series.enclose,Distinct]⟩,by simp [Series.enclose,LocalRange]⟩
  resolve ok := (line.resolve ok).block

private theorem enclosed_sound {f d select} (sound : PrefixPicker f select)
    (lim : d ≤ 16) (hit : enclosed (selectWalk select) true f d ρ e = some a) :
    Enclosed f d ρ e a := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    have down : d ≤ 16 := by omega
    rw [enclosed] at hit
    dsimp only at hit
    split at hit
    · rename_i labels
      have tree := numbers_sound hit
      refine ⟨fun val => numeric_size tree val,fun loc => tree.ranges loc,?_⟩
      intro s h δ base proj u ok
      have t := project_tree tree labels ok
      exact .trace lim (.base (.base (.base (.base (.base (.base t))))))
    split at hit <;> try contradiction
    · obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact (ih down sub).group
    · split at hit <;> try contradiction
      obtain ⟨_,walk,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact (enclosed_line (fun hit => sound (fun child => ih down child) hit) (selectWalk_hit.mp walk)).block
    all_goals
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨_,left,_,right,rfl⟩ := hit
      apply Enclosed.pair down _ (ih down left) (ih down right)
      simp

private theorem prior_value {f} (pick : scopedPick .mixedBindings true (some f) ρ e = some (.num,a)) :
    PrefixValue f ρ e a .num := by
  simp only [scopedPick] at pick
  split at pick
  · rename_i prior
    cases pick
    exact prefix_value prior
  · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp pick
    cases eq
    have tree := enclosed_sound (by intro d j pick child ρ e a hit; exact mixed_prefix child hit) (by decide) hit
    exact ⟨tree.size,fun loc => (tree.ranges loc).1,fun ok => .num (tree.resolve ok)⟩

private theorem tested_value {f} (pick : testedPick f ρ e = some (.num,a)) :
    PrefixValue f ρ e a .num := by
  simp only [testedPick,extendPick] at pick
  split at pick
  · rename_i prior
    cases pick
    exact prior_value prior
  · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp pick
    cases eq
    have tree := enclosed_sound (tested_prefix f) (by decide) hit
    exact ⟨tree.size,fun loc => (tree.ranges loc).1,fun ok => .num (tree.resolve ok)⟩

private theorem scoped_value {f} (pick : checkedPrefixPick .negated true (some f) ρ e = some (.num,a)) :
    PrefixValue f ρ e a .num := by
  simp only [checkedPrefixPick,extendPick] at pick
  split at pick
  · rename_i prior
    cases pick
    exact tested_value prior
  · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp pick
    cases eq
    have tree := enclosed_sound (negated_prefix f) (by decide) hit
    exact ⟨tree.size,fun loc => (tree.ranges loc).1,fun ok => .num (tree.resolve ok)⟩

private inductive Prefix (f : Ident) (base : Span) : Context → List SStmt → Writes → Nat → Prop
  | done {ρ : Context} : Prefix f base ρ [] ⟨[(base,.state)],[]⟩ 0
  | step (b : Sequential.Binding) {ρ ss u v ann n : _}
      (agree : Annotated.agrees .num ann) (init : PrefixValue f ρ b.value u .num)
      (small : u.height ≤ 16) (rest : Prefix f base (push ρ b.binder.text .num) ss v n) :
      Prefix f base ρ (Annotated.stmt b ann :: ss) (u.marks.thenWrite v) (max (3*(u.height-1)) n)

private theorem prefix_ok {f base extra} (ok : receiverNumbers f base ρ ss = some (w,extra)) :
    Prefix f base ρ ss w extra := by
  induction ss generalizing ρ w extra with
  | nil => simp [receiverNumbers,scanGroups] at ok; obtain ⟨rfl,rfl⟩ := ok; exact .done
  | cons st ss ih =>
    rw [receiverNumbers,scanGroups.eq_def] at ok
    split at ok <;> try contradiction
    rename_i x lhs pat ann rhs pos tail shape
    cases shape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i pick
    split at ok <;> try contradiction
    rename_i small
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨_,_⟩,rest,eq⟩ := ok
    cases eq
    exact .step ⟨x,lhs,pat,rhs,pos⟩ good.2 (scoped_value pick) (by rcases small with h | ⟨h,_⟩ <;> omega) (ih rest)

private theorem Prefix.ranges {f level base extra} (ok : Prefix f base ρ ss w extra)
    (loc : Syntax.SuffixAt level p ss (.mk .selfValue base)) : Fits p w := by
  induction ok generalizing p with
  | done =>
    exact ⟨⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩,by simp [LocalRange]⟩
  | step b _ init _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location (b := b) loc
    exact (init.range l).concat (ih r) (within l) sub sep

private theorem local_fits {base body group ls f proj extra}
    (steps : receiverNumbers f base ρ ls = some (w,extra))
    (loc : Syntax.Located p (localField base body group ls f proj)) :
    Fits proj (copyMarks group w proj) := by
  obtain ⟨inner,lt⟩ := loc.tight.projection
  obtain ⟨_,_,inside,endPos,here⟩ := inner.suffix
  have fits := (prefix_ok steps).ranges here
  exact ⟨Mixed.enclose (Mixed.enclose fits.1 inside (.inr endPos))
    inner.span (.inr lt), (widen fits (inner.span.trans inside)).2⟩

private theorem Prefix.nodes {f base method d env want sizes i extra} (ok : Prefix f base ρ ss w extra)
    (run : scanAt d s method env false want sizes ss (.mk .selfValue base) = some i) :
    2*ss.length + extra + 3*(sizes.map (·.nodes)).sum + 3 ≤ 3*i.size.nodes := by
  induction ok generalizing env sizes with
  | done =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,_,rfl⟩ := run
    simp [node]
    omega
  | @step b ρ ss u v ann n agree init small _ ih =>
    obtain ⟨_,_,val,tail⟩ := Annotated.scan_step b run
    have bound := init.size val
    have len := ih tail
    cases ann <;> simp [node,leaf] at len <;> simp only [List.length_cons] <;> omega

private theorem alias_fits (rev : Bool) {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (r : FieldLt) (u : Ident) (path : Span)
    (loc : Syntax.Located p (aliasInOrder rev op r u path)) :
    Fits r.root ⟨r.marks,[(path,u.text)]⟩ := by
  cases rev
  · have test := Scope.Test.compare (ns := []) (rule := Scope.syntaxRule) (op := op)
      r.root (cmp.imp_right fun eq => ⟨eq,.inr (by exact True.intro)⟩)
      (.field (.named u path) r.base r.field r.proj trivial) (.lit r.value r.rhs)
    exact test.ranges loc

  · have test := Scope.Test.compare (ns := []) (rule := Scope.syntaxRule) (op := op)
      r.root (cmp.imp_right fun eq => ⟨eq,.inl (by exact True.intro)⟩)
      (.lit r.value r.rhs) (.field (.named u path) r.base r.field r.proj trivial)
    exact test.ranges loc

/-- The field token is justified by independent inference on the actual
projection. In the receiver view only its schema lookup is needed. -/
private theorem field_token {base f proj method env d want i actual}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (hit : Hit initializer ρ (receiverField base f proj) .num a)
    (val : expr s method (d+1) env false want (.mk (.field actual f) proj) = some i) :
    Resolved s h ρ (receiverField base f proj) .num a := by
  rw [expr] at val
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
  obtain ⟨_,_,_,_,sort,lookup,_⟩ := val
  have run : expr s h.1.isSome 16 (Sequential.locals h []) false none
      (receiverField base f proj) = some ⟨sort,node [leaf]⟩ := by
    simp [receiverField,expr,Sequential.locals,formalNames,has,lookup,guard,show (SortTy.state == SortTy.state) = true from rfl]
  exact (resolve hit placed sig has rfl run).1

private theorem has_self {env action want i}
    (placed : Syntax.Placed h.2) (sig : Signature s h)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self")
    (last : expr s h.1.isSome 16 env action want (.mk .selfValue sp) = some i) :
    h.2.selfParam.isSome = true := by
  rw [expr] at last
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at last
  obtain ⟨_,hit,rfl⟩ := last
  rw [same] at hit
  have params := sig.2.2
  unfold Params at params
  split at params
  · rename_i absent none
    simp [Sequential.locals,formalNames,absent,none] at hit
  · rename_i present _
    simp [present]
  · rename_i x ty pos absent one
    have ne := placed.param_name (x := x) (t := ty) (sp := pos) (by simp [one])
    simp [Sequential.locals,formalNames,absent,one,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)] at hit
  · contradiction

private theorem alias_charge {env zs t} (rev : Bool) (op : _root_.Surface.BinaryOp)
    (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
    (slot : Hit initializer ρ (receiverField r.base r.field r.proj) .num a)
    (placed : Syntax.Placed h.2) (sig : Signature s h)
    (check : scanAt 16 s h.1.isSome env (h.2.kind == .action) (some (resultSort h.2)) zs
      [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (aliasInOrder rev op r u path) q] (.mk .selfValue sp) = some t)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self") :
    h.2.selfParam.isSome = true ∧ 13 + 3 * (zs.map (·.nodes)).sum ≤ 3 * t.size.nodes ∧
      Resolved s h ρ (receiverField r.base r.field r.proj) .num a := by
  obtain ⟨i,init,after⟩ := scanAt_step ⟨x,lhs,pat,.mk .selfValue v,pos⟩ check
  simp only [scanAt,List.forIn_cons,List.forIn_nil,pure,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at after
  obtain ⟨_,⟨_,⟨_,_,c,val,_,_,rfl⟩,_,rfl⟩,j,last,eq⟩ := after
  have has := has_self placed sig same init
  cases rev <;> simp only [aliasInOrder,aliasTest,Bool.false_eq_true,↓reduceIte] at val
  all_goals
    obtain ⟨_,_,_,_,left,right,_,size,_⟩ := Operands.sizes_of val
    first
    | refine ⟨has,?_,field_token (d := 14) placed sig has slot left⟩
    | refine ⟨has,?_,field_token (d := 14) placed sig has slot right⟩
    rw [← eq]
    simp [node,leaf,size]
    omega

/-- Invert the independent source walk once for both ordinary lets and
grouped projections. An annotation consumes a source leaf and the
initializer is always checked in the incoming environment. -/
private theorem action_binding_input (b : Sequential.Binding) {ann m env action want zs t}
    (check : scanAt 16 s m env action want zs (Annotated.stmt b ann :: ss) e = some t) :
    ∃ expected i, expr s m 16 env false expected b.value = some i ∧
      scanAt 16 s m ((b.binder.text,i.ty) :: env) action want
        (node ([leaf,i.size] ++ ann.toList.map (fun _ => leaf)) :: zs) ss e = some t := by
  simp only [scanAt,Annotated.stmt,List.forIn_cons,pure,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.some.injEq] at check
  obtain ⟨_,⟨_,⟨_,oneName,_,_,i,val,_,_,rfl⟩,after⟩,_,last,eq⟩ := check
  simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at oneName
  obtain ⟨_,_,rfl⟩ := oneName
  refine ⟨_,i,val,?_⟩
  simp only [scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨_,after,_,last,eq⟩

/-- Each empty scope contributes a block and an expression node to
independent inference, covering the two recursive translation calls. -/
private theorem wrap_nodes {method d env want base gs i}
    (val : expr s method d env false want (wrapSelf base gs) = some i) :
    2 * gs.length + 1 ≤ i.size.nodes := by
  induction gs generalizing d i with
  | nil =>
    cases d with
    | zero => contradiction
    | succ d =>
      simp only [wrapSelf,expr,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,_,rfl⟩ := val
      simp [leaf,node]
  | cons bg gs ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨b,g⟩ := bg
      rw [wrapSelf,expr] at val
      simp only [block,List.forIn_nil,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,pure,Option.some.injEq] at val
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := val
      have := ih sub
      simp [node]
      omega

/-- Resolve both placements from independent inference in the incoming
scope. A guard leaves that scope unchanged for the remaining statements. -/
private theorem charge {env zs t} (tree : Proposed sp ρ ss w k) (placed : Syntax.Placed h.2)
    (sig : Signature s h)
    (check : scanAt 16 s h.1.isSome env (h.2.kind == .action) (some (resultSort h.2)) zs
      ss (.mk .selfValue sp) = some t)
    (same : env.lookup "self" = (Sequential.locals h []).lookup "self") :
    h.2.selfParam.isSome = true ∧ k + 3 * (zs.map (·.nodes)).sum ≤ 3 * t.size.nodes ∧
      Steps (Resolved s h) sp ρ ss w k := by
  induction tree generalizing env zs with
  | done =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at check
    obtain ⟨v,last,eq⟩ := check
    refine ⟨?_,by simp [← eq,node]; omega,.done⟩
    exact has_self placed sig same last
  | requireStep ok _ ih =>
    simp only [scanAt,List.forIn_cons,pure,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at check
    obtain ⟨_,⟨_,⟨_,_,i,val,_,_,rfl⟩,after⟩,_,last,eq⟩ := check
    obtain ⟨has,len,rest⟩ := ih (env := env) (zs := node [i.size] :: zs) (by
      simp only [scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
      exact ⟨_,after,_,last,eq⟩) same
    obtain ⟨valid,cost⟩ := resolve (guard_input ok) placed sig has same val
    simp [node] at len
    exact ⟨has,by omega,.requireStep (ok.imp_right fun pair => ⟨pair.1,valid⟩) rest⟩
  | @letStep b _ _ _ _ _ _ ann agree name root ok _ ih =>
    obtain ⟨_,_,val,after⟩ := action_binding_input b check
    obtain ⟨has,len,rest⟩ := ih after
      (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm name),same])
    obtain ⟨valid,cost⟩ := resolve ok placed sig has same val
    refine ⟨has,?_,.letStep b agree name root valid rest⟩
    cases ann <;> simp [node,leaf] at len <;> omega
  | groupedStep x lhs pat base body group f proj pos name slot _ ih
  | groupedIntStep x lhs pat base body group f proj pos _ name slot _ ih =>
    obtain ⟨_,_,val,after⟩ := action_binding_input ⟨x,lhs,pat,scopedField base body group f proj,pos⟩ check
    obtain ⟨has,len,rest⟩ := ih after
      (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm name),same])
    have field := field_token (d := 15) placed sig has slot val
    refine ⟨has,?_,?plan⟩
    case plan =>
      first
      | exact .groupedStep x lhs pat base body group f proj pos name field rest
      | exact .groupedIntStep x lhs pat base body group f proj pos (by assumption) name field rest
    dsimp only at val
    unfold scopedField at val
    rw [expr] at val
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
    obtain ⟨v,sub,_,_,_,_,rfl⟩ := val
    rw [expr] at sub
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at sub
    obtain ⟨_,_,rfl⟩ := sub
    simp [node,leaf] at len
    omega
  | wrapStep x lhs pat base body group gs f proj pos lim agree name slot _ ih =>
    obtain ⟨_,_,val,after⟩ := action_binding_input ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩ check
    obtain ⟨has,len,rest⟩ := ih after
      (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm name),same])
    have field := field_token (d := 15) placed sig has slot val
    refine ⟨has,?_,.wrapStep x lhs pat base body group gs f proj pos lim agree name field rest⟩
    dsimp only at val
    rw [wrappedField,expr] at val
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
    obtain ⟨v,sub,_,_,_,_,rfl⟩ := val
    have cost := wrap_nodes (base := base) (gs := (body,group)::gs) sub
    simp [node,leaf] at len
    simp only [List.length_cons] at cost
    omega
  | @localStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ lim agree name slot _ ih
  | @copyStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ lim agree name slot _ ih
  | @groupStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ lim agree name slot _ ih
  | @fieldStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ lim agree name slot _ ih =>
    obtain ⟨_,_,val,after⟩ := action_binding_input ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ check
    obtain ⟨has,len,rest⟩ := ih after
      (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm name),same])
    have field := field_token (d := 15) placed sig has slot val
    refine ⟨has,?_,?_⟩
    case refine_2 =>
      first
      | exact .localStep x lhs pat base body group f proj pos lim agree name field rest
      | exact .groupStep x lhs pat base body group f proj pos lim agree name field rest
      | exact .fieldStep x lhs pat base body group f proj pos lim agree name field rest
      | exact .copyStep x lhs pat base body group f proj pos lim agree name field rest
    dsimp only at val
    rw [localField,expr] at val
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at val
    obtain ⟨v,sub,_,_,_,_,rfl⟩ := val
    rw [expr] at sub
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at sub
    obtain ⟨_,run,rfl⟩ := sub
    simp [node,leaf] at len
    first
    | have cost := (prefix_ok (field_keep f (group_keep (ρ := empty) (copy_keep lim)))).nodes (d := 14) (sizes := []) (want := some .state) run
    | have cost := (prefix_ok (field_keep f (group_keep lim))).nodes (d := 14) (sizes := []) (want := some .state) run
    | have cost := (prefix_ok (field_keep f lim)).nodes (d := 14) (sizes := []) (want := some .state) run
    | have cost := (prefix_ok lim).nodes (d := 14) (sizes := []) (want := some .state) run
    simp at cost ⊢
    omega
  | stateStep x lhs pat v pos r u path q name used slot =>
    obtain ⟨has,room,res⟩ := alias_charge false .lt x lhs pat v pos r u path q slot placed sig check same
    exact ⟨has,room,.stateStep x lhs pat v pos r u path q name used res⟩
  | stateEqStep x lhs pat v pos r u path q name used slot =>
    obtain ⟨has,room,res⟩ := alias_charge false .eq x lhs pat v pos r u path q slot placed sig check same
    exact ⟨has,room,.stateEqStep x lhs pat v pos r u path q name used res⟩
  | stateRevStep x lhs pat v pos r u path q name used slot =>
    obtain ⟨has,room,res⟩ := alias_charge true .eq x lhs pat v pos r u path q slot placed sig check same
    exact ⟨has,room,.stateRevStep x lhs pat v pos r u path q name used res⟩

/-- Independent inference charges the initializer in the old environment.
Only the dedicated receiver spelling has to survive extension. -/
theorem derive (plan : Proposed sp empty ss w k) (placed : Syntax.Placed h.2)
    (sig : Signature s h) (input : BodyInput s h) (size : Budget s h)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    h.2.selfParam.isSome = true ∧ k ≤ 768 ∧ Steps (Resolved s h) sp empty ss w k := by
  obtain ⟨t,run,_⟩ := input
  have cap := size t run
  rw [shape] at run
  have scan : scanAt 16 s h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
      (some (resultSort h.2)) [] ss (.mk .selfValue sp) = some t := run
  obtain ⟨has,len,resolved⟩ := charge plan placed sig scan rfl
  exact ⟨has,by omega,resolved⟩

theorem Plan.derive (plan : Plan sp empty ss w k) (placed : Syntax.Placed h.2)
    (sig : Signature s h) (input : BodyInput s h) (size : Budget s h)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    h.2.selfParam.isSome = true ∧ k ≤ 768 := by
  obtain ⟨has,small,_⟩ := ActionScope.derive (Plan.extend plan) placed sig input size shape
  exact ⟨has,small⟩

private theorem alias_range (rev : Bool) {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
    (loc : Suffix p [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (aliasInOrder rev op r u path) q] (.mk .selfValue sp)) :
    Fits p (aliasMarks v r u path sp) := by
  obtain ⟨l,_,sub,sep,rest⟩ := binding_location
    (b := ⟨x,lhs,pat,.mk .selfValue v,pos⟩) loc
  have single {a b} (inside : Inside a b) : Fits a ⟨[(b,.state)],[]⟩ :=
    ⟨⟨List.forall_mem_singleton.mpr inside,List.pairwise_singleton _ _⟩,by simp [LocalRange]⟩
  cases rev
  · obtain ⟨c,_,tail,gap,last⟩ := SuffixAt.require rest
    exact (single l.tight.span).concat ((alias_fits false cmp r u path c).concat
      (single last.nil.span) c.span tail gap) l.span sub sep
  · obtain ⟨c,_,tail,gap,last⟩ := SuffixAt.require rest
    exact (single l.tight.span).concat ((alias_fits true cmp r u path c).concat
      (single last.nil.span) c.span tail gap) l.span sub sep

private theorem ranges (plan : Proposed sp ρ ss w k) (loc : Suffix p ss (.mk .selfValue sp)) : Fits p w := by
  induction plan generalizing p with
  | done => exact ⟨⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩,
      by simp [LocalRange]⟩
  | @requireStep _ c _ _ _ _ _ ok _ ih =>
    cases c
    obtain ⟨l,_,sub,sep,r⟩ := SuffixAt.require loc
    exact (initial_range (guard_input ok) l).concat (ih r) l.span sub sep
  | letStep b _ _ _ ok _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location (b := b) loc
    exact (initial_range ok l).concat (ih r) (within l) sub sep
  | groupedStep x lhs pat base body group f proj pos _ _ _ ih
  | groupedIntStep x lhs pat base body group f proj pos _ _ _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,scopedField base body group f proj,pos⟩) loc
    exact (group_fits (gs := []) l).concat (ih r) (within l) sub sep
  | wrapStep x lhs pat base body group gs f proj pos _ _ _ _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩) loc
    exact (group_fits l).concat (ih r) (within l) sub sep
  | @localStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ steps _ _ _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    exact (local_fits (ρ := empty) (field_keep f (group_keep (copy_keep steps))) l).concat (ih r) (within l) sub sep
  | @copyStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ steps _ _ _ _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    exact (local_fits (field_keep f (group_keep steps)) l).concat (ih r) (within l) sub sep
  | @groupStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ steps _ _ _ _ ih
  | @fieldStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ steps _ _ _ _ ih =>
    have actual : receiverNumbers f base γ (b::ls) = some (ps,extra) := by first | exact field_keep f steps | exact steps
    obtain ⟨l,_,sub,sep,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    exact (local_fits actual l).concat (ih r) (within l) sub sep
  | stateStep x lhs pat v pos r u path q _ _ _ =>
    exact alias_range false (.inl rfl) x lhs pat v pos r u path q loc
  | stateEqStep x lhs pat v pos r u path q _ _ _ =>
    exact alias_range false (.inr rfl) x lhs pat v pos r u path q loc
  | stateRevStep x lhs pat v pos r u path q _ _ _ =>
    exact alias_range true (.inr rfl) x lhs pat v pos r u path q loc

theorem Plan.range (plan : Plan sp ρ ss w k) (loc : Suffix p ss (.mk .selfValue sp)) : Fits p w :=
  ranges (Plan.extend plan) loc

private def priorRoot : SExpr → Bool
  | .mk (.bool _) _ | .mk (.int _) _ | .mk (.path _) _ | .mk (.unary ..) _
  | .mk (.binary ..) _ | .mk (.block _) _ => true
  | _ => false

private theorem prior_root (ok : priorRoot e) : ValueRoot e := by
  unfold priorRoot at ok
  split at ok <;> first | constructor | contradiction

/-- Only a projection on the receiver is added. The expression picker
already handles its marks. Independent inference resolves the field. -/
private def ordinary : SExpr → Bool
  | .mk (.field (.mk .selfValue _) _) _ => true
  | e => priorRoot e

private theorem ordinary_root (ok : ordinary e) : ValueRoot e := by
  unfold ordinary at ok
  split at ok
  · exact .projection
  · exact prior_root ok

private def aliasOp (equality : Bool) : _root_.Surface.BinaryOp → Bool
  | .lt => true
  | .eq => equality
  | _ => false

private theorem aliasOp_sound {eqOn op} (h : aliasOp eqOn op = true) : op = .lt ∨ op = .eq := by
  unfold aliasOp at h
  split at h <;> simp_all

private def peel : Nat → SExpr → Option (Span × Layers)
  | _, .mk .selfValue base => some (base,[])
  | d+1, .mk (.block (.mk [] e b)) g => do
    let (base,gs) ← peel d e
    return (base,(b,g)::gs)
  | _, _ => none

private theorem peel_sound {d base gs} (hit : peel d e = some (base,gs)) :
    e = wrapSelf base gs ∧ gs.length ≤ d := by
  induction d generalizing e gs with
  | zero =>
    rw [peel.eq_def] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨rfl,by simp⟩
  | succ d ih =>
    rw [peel.eq_def] at hit
    split at hit <;> try contradiction
    · cases hit
      exact ⟨rfl,by simp⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨⟨_,_⟩,sub,eq⟩ := hit
      cases eq
      rename_i eqd _ _
      cases eqd
      obtain ⟨rfl,len⟩ := ih sub
      exact ⟨rfl,by simpa using len⟩

private theorem peel_wrap (base : Span) {gs : Layers} {d : Nat} (lim : gs.length ≤ d) :
    peel d (wrapSelf base gs) = some (base,gs) := by
  induction gs generalizing d with
  | nil => simp [wrapSelf,peel]
  | cons bg gs ih =>
    obtain ⟨b,g⟩ := bg
    cases d with
    | zero => simp at lim
    | succ d => simp [wrapSelf,peel,ih (d := d) (by simpa using lim)]

/-- The alias is scoped to a terminal field comparison. It never enters
the numeric view. An integer projection can precede any scanned suffix. -/
private def receiverPrefix (copies groups : Bool) (ops : ArithmeticRoots) (f : Ident) (base : Span) (ρ : Context) (ss : List SStmt) :
    Option (Writes × Nat) :=
  if groups then
    match ops with
    | .negated => receiverNumbers f base ρ ss
    | .tested => scanGroups .tested true (some f) base ρ ss
    | .mixedBindings => scanGroups .mixedBindings true (some f) base ρ ss
    | .bindings => scanGroups .bindings true (some f) base ρ ss
    | .enclosed => scanGroups .trees true (some f) base ρ ss
    | .fields => scanGroups .trees false (some f) base ρ ss
    | .trees => receiverGroups base ρ ss
    | _ => scanGroups ops false none base ρ ss
  else if copies then (receiverCopies base ρ ss).map fun ps => (ps,0)
  else (receiverLocals base ss).map fun ps => (⟨ps,[]⟩,0)

private theorem receiverPrefix_sound {copies groups ops f base extra}
    (hit : receiverPrefix copies groups ops f base ρ ss = some (w,extra)) :
    receiverNumbers f base ρ ss = some (w,extra) := by
  unfold receiverPrefix at hit
  split at hit
  · split at hit
    · exact hit
    · exact enclosed_keep (ops := .tested) (wrap := true) f (fun h => h) hit
    · exact enclosed_keep (ops := .mixedBindings) (wrap := true) f (fun h => keep_testedPick h) hit
    · exact enclosed_keep (ops := .bindings) (wrap := true) f
        (fun h => keep_testedPick (scoped_extend (ops := .bindings) (wrap := true) rfl h)) hit
    · exact enclosed_keep (ops := .trees) (wrap := true) f
        (fun h => keep_testedPick (scoped_extend (ops := .trees) (wrap := true) rfl h)) hit
    · exact enclosed_keep (ops := .trees) (wrap := false) f
        (fun h => keep_testedPick (scoped_extend (ops := .trees) (wrap := false) rfl h)) hit
    · exact field_keep f hit
    · exact field_keep f (extend_groups hit)
  split at hit
  · obtain ⟨_,ok,h⟩ := Option.map_eq_some_iff.mp hit
    cases h
    exact field_keep f (group_keep ok)
  obtain ⟨_,ok,h⟩ := Option.map_eq_some_iff.mp hit
  cases h
  exact field_keep f (group_keep (copy_keep ok))

private def receiverStep (equality flipped ascribed recursive bindings copies groups : Bool) (ops : ArithmeticRoots) (pick : Annotated.Picker) (sp : Span) (ρ : Context) (x : Ident)
    (rest : Unit → Option (Writes × Nat)) :
    Option _root_.Surface.TypeExpr → SExpr → List SStmt → Option (Writes × Nat)
  | ann, .mk (.field (.mk (.block (.mk [] e _)) wrapSpan) f) proj, _ => do
    if (ann.isNone || ascribed) && Annotated.agrees .num ann then
      let some (base,gs) := peel (if recursive then 15 else 0) e | none
      let some (.num,_) := pick ρ (receiverField base f proj) | none
      let (w,k) ← rest ()
      return ((wrappedMarks base wrapSpan gs proj).thenWrite w,max (2*gs.length+12) (k+2))
    else none
  | ann, .mk (.field (.mk (.block (.mk (b::ls) (.mk .selfValue base) _)) recvSpan) f) proj, _ => do
    if bindings && Annotated.agrees .num ann then
      let some (ps,extra) := receiverPrefix copies groups ops f base ρ (b::ls) | none
      let some (.num,_) := pick ρ (receiverField base f proj) | none
      let (w,k) ← rest ()
      return ((copyMarks recvSpan ps proj).thenWrite w,max (2*(b::ls).length+extra+12) (k+2))
    else none
  | none, .mk .selfValue v, [.require (.mk (.binary op
      (.mk (.field (.mk (.path ⟨[u],path⟩) base) f) proj) (.mk (.int i) litPos)) root) _] => do
    if u.text = x.text ∧ aliasOp equality op then
      let some (.num,_) := pick ρ (receiverField base f proj) | none
      return (aliasMarks v ⟨base,f,proj,i,litPos,root⟩ u path sp,13)
    else none
  | none, .mk .selfValue v, [.require (.mk (.binary .eq (.mk (.int i) litPos)
      (.mk (.field (.mk (.path ⟨[u],path⟩) base) f) proj)) root) _] => do
    if u.text = x.text ∧ flipped then
      let some (.num,_) := pick ρ (receiverField base f proj) | none
      return (aliasMarks v ⟨base,f,proj,i,litPos,root⟩ u path sp,13)
    else none
  | _, _, _ => none

/-- Syntax alone determines the recording schedule and fuel. No
checker state, successful translation or supplied local table is read. -/
private def scanRoots (extended equality flipped ascribed recursive bindings copies groups : Bool) (ops : ArithmeticRoots) (eligible : SExpr → Bool) (test pick : Annotated.Picker) (sp : Span) : Context → List SStmt → Option (Writes × Nat)
  | _, [] => some (⟨[(sp,.state)],[]⟩,3)
  | ρ, .require c _ :: ss => do
    let some (.flag,a) := test ρ c | none
    let (w,k) ← scanRoots extended equality flipped ascribed recursive bindings copies groups ops eligible test pick sp ρ ss
    return (a.marks.thenWrite w,max (3*a.height+2) (k+1))
  | ρ, .let_ (.mk (.path ⟨[x],_⟩) _) ann v _ :: ss => do
    if x.text = "self" then none
    else if eligible v then
      let (j,a) ← pick ρ v
      if Annotated.agrees j ann then
        let (w,k) ← scanRoots extended equality flipped ascribed recursive bindings copies groups ops eligible test pick sp (push ρ x.text j) ss
        return (a.marks.thenWrite w,max (3*a.height+3) (k+2))
      else none
    else if extended then
      receiverStep equality flipped ascribed recursive bindings copies groups ops pick sp ρ x (fun _ => scanRoots extended equality flipped ascribed recursive bindings copies groups ops eligible test pick sp (push ρ x.text .num) ss) ann v ss
    else none
  | _, _ => none

abbrev scanUsing (test pick : Annotated.Picker) (sp : Span) :=
  scanRoots true true true true true true true true .negated ordinary test pick sp

/-- Freeze the previous root filter with the same guard and binding pickers. -/
def beforeProjection (pick : Annotated.Picker) :=
  scanRoots false false false false false false false false .leaves priorRoot (extendPick (Annotated.typedPick 16) pick) pick

def beforeReceivers (pick : Annotated.Picker) :=
  scanRoots false false false false false false false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

/-- Earlier scans only recognized strict comparison on an alias. -/
def beforeAliasEquality (pick : Annotated.Picker) :=
  scanRoots true false false false false false false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

/-- Freeze the field-first scanner for preservation and strict-gain tests. -/
def beforeLiteralAlias (pick : Annotated.Picker) :=
  scanRoots true true false false false false false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

/-- The grouped receiver branch used to accept only an inferred binder. -/
def beforeGroupedInt (pick : Annotated.Picker) :=
  scanRoots true true true false false false false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

/-- Previous scan, allowing exactly one receiver group. -/
def beforeWrapped (pick : Annotated.Picker) :=
  scanRoots true true true true false false false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeLocals (pick : Annotated.Picker) :=
  scanRoots true true true true true false false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeCopies (pick : Annotated.Picker) :=
  scanRoots true true true true true true false false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeCopyGroups (pick : Annotated.Picker) :=
  scanRoots true true true true true true true false .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeGroupedArithmetic (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .leaves ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeBareArithmetic (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .grouped ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeFieldArithmetic (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .trees ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeEnclosedFields (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .fields ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeNestedFields (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .enclosed ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeMixedFields (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .bindings ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeTestedFields (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .mixedBindings ordinary (extendPick (Annotated.typedPick 16) pick) pick

def beforeNegatedFields (pick : Annotated.Picker) :=
  scanRoots true true true true true true true true .tested ordinary (extendPick (Annotated.typedPick 16) pick) pick

abbrev analyzeWith (pick : Annotated.Picker) :=
  scanUsing (extendPick (Annotated.typedPick 16) pick) pick

abbrev analyze := analyzeWith initializer

private theorem scan_sound {extended equality flipped ascribed recursive bindings copies groups : Bool} {ops : ArithmeticRoots} {eligible : SExpr → Bool} {test pick : Annotated.Picker}
    (root : ∀ {e}, eligible e → ValueRoot e)
    (acceptTest : ∀ {ρ c a}, test ρ c = some (.flag,a) → GuardHit (Hit pick) ρ c a)
    (hit : scanRoots extended equality flipped ascribed recursive bindings copies groups ops eligible test pick sp ρ ss = some (w,k)) :
    Steps (Hit pick) sp ρ ss w k := by
  induction ss generalizing ρ w k with
  | nil =>
    simp [scanRoots] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact .done
  | cons stmt ss ih =>
    rw [scanRoots.eq_def] at hit
    split at hit
    · contradiction
    · rename_i eq
      cases eq
      split at hit <;> try contradiction
      rename_i ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨⟨_,_⟩,tail,eq⟩ := hit
      cases eq
      exact .requireStep (acceptTest ok) (ih tail)
    · rename_i x lhs pat ann v pos _ eq
      cases eq
      split at hit <;> try contradiction
      split at hit
      case isFalse =>
        split at hit <;> try contradiction
        rw [receiverStep.eq_def] at hit
        split at hit
        · split at hit <;> try contradiction
          rename_i compat
          split at hit <;> try contradiction
          rename_i peeled
          obtain ⟨rfl,bound⟩ := peel_sound peeled
          split at hit <;> try contradiction
          rename_i hitField
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
          obtain ⟨⟨_,_⟩,rest,eq⟩ := hit
          cases eq
          rw [Bool.and_eq_true] at compat
          exact .wrapStep x lhs pat _ _ _ _ _ _ pos
            (Nat.le_trans bound (by split <;> decide)) compat.2 (by assumption) hitField (ih rest)
        · split at hit <;> try contradiction
          rename_i compat
          split at hit <;> try contradiction
          rename_i steps
          split at hit <;> try contradiction
          rename_i hitField
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
          obtain ⟨⟨_,_⟩,rest,eq⟩ := hit
          cases eq
          rw [Bool.and_eq_true] at compat
          exact .fieldStep x lhs pat _ _ _ _ _ pos
            (receiverPrefix_sound steps) compat.2 (by assumption) hitField (ih rest)
        · split at hit <;> try contradiction
          rename_i kind
          split at hit <;> try contradiction
          rename_i hitField
          cases hit
          obtain ⟨same,op⟩ := kind
          rcases aliasOp_sound op with rfl | rfl
          · exact .stateStep x lhs pat _ pos ⟨_,_,_,_,_,_⟩ _ _ _ (by assumption) same hitField
          · exact .stateEqStep x lhs pat _ pos ⟨_,_,_,_,_,_⟩ _ _ _ (by assumption) same hitField
        · split at hit <;> try contradiction
          rename_i good
          split at hit <;> try contradiction
          rename_i hitField
          cases hit
          exact .stateRevStep x lhs pat _ pos ⟨_,_,_,_,_,_⟩ _ _ _ (by assumption) good.1 hitField
        · contradiction
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure] at hit
      obtain ⟨⟨_,_⟩,ok,tail⟩ := hit
      split at tail <;> try contradiction
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at tail
      obtain ⟨⟨_,_⟩,rest,eq⟩ := tail
      cases eq
      exact .letStep ⟨x,lhs,pat,v,pos⟩ (by assumption) (by assumption)
        (root (by assumption)) ok (ih rest)
    · contradiction

private theorem guard_iff {pick : Annotated.Picker} :
    extendPick (Annotated.typedPick 16) pick ρ e = some (.flag,a) ↔
      GuardHit (Hit pick) ρ e a := by
  unfold GuardHit Hit extendPick
  cases h : Annotated.typedPick 16 ρ e <;> simp

theorem analyze_sound {pick : Annotated.Picker}
    (hit : analyzeWith pick sp ρ ss = some (w,k)) :
    Steps (Hit pick) sp ρ ss w k :=
  scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit

/-- A plan determines the same schedule and budget as the executable
source scan, including when inferred and annotated steps alternate. -/
theorem Steps.analyzed {pick : Annotated.Picker}
    (plan : Steps (Hit pick) sp ρ ss w k) :
    analyzeWith pick sp ρ ss = some (w,k) := by
  induction plan with
  | done => rfl
  | requireStep ok _ ih =>
    unfold analyzeWith scanUsing at ih ⊢
    simp [scanRoots,guard_iff.mpr ok,ih]
  | letStep b agree name root ok _ ih =>
    unfold Hit at ok
    have plain : ordinary b.value := by
      generalize b.value = e at root ⊢
      cases root <;> rfl
    unfold analyzeWith scanUsing at ih ⊢
    simp [Annotated.stmt,scanRoots,name,plain,ok,agree,ih]
  | groupedStep x lhs pat base body group f proj pos name slot _ ih =>
    unfold Hit at slot
    unfold analyzeWith scanUsing at ih ⊢
    simp [Sequential.Binding.stmt,scopedField,scanRoots,name,ordinary,priorRoot,receiverStep,peel,wrappedMarks,wrapTypes,scopedMarks,Annotated.agrees,slot,ih]
  | groupedIntStep x lhs pat base body group f proj pos agree name slot _ ih =>
    unfold Hit at slot
    unfold analyzeWith scanUsing at ih ⊢
    simp [Annotated.stmt,scopedField,scanRoots,name,ordinary,priorRoot,receiverStep,peel,wrappedMarks,wrapTypes,scopedMarks,agree,slot,ih]
  | wrapStep x lhs pat base body group gs f proj pos lim agree name slot _ ih =>
    unfold Hit at slot
    unfold analyzeWith scanUsing at ih ⊢
    simp [Annotated.stmt,wrappedField,scanRoots,name,ordinary,priorRoot,receiverStep,
      peel_wrap base lim,agree,slot,ih]
  | @localStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ lim agree name slot _ ih =>
    unfold Hit at slot
    unfold analyzeWith scanUsing at ih ⊢
    simp [Annotated.stmt,localField,scanRoots,name,ordinary,priorRoot,receiverStep,
      receiverPrefix,field_keep f (group_keep (copy_keep lim)),copyMarks,localMarks,Writes.mark,agree,slot,ih]
  | @copyStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ lim agree name slot _ ih =>
    unfold Hit at slot
    unfold analyzeWith scanUsing at ih ⊢
    simp [Annotated.stmt,localField,scanRoots,name,ordinary,priorRoot,receiverStep,
      receiverPrefix,field_keep f (group_keep lim),agree,slot,ih]
  | @groupStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ lim agree name slot _ ih
  | @fieldStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ lim agree name slot _ ih =>
    have actual : receiverNumbers f base γ (b::ls) = some (ps,extra) := by first | exact field_keep f lim | exact lim
    unfold Hit at slot
    unfold analyzeWith scanUsing at ih ⊢
    simp [Annotated.stmt,localField,scanRoots,name,ordinary,priorRoot,receiverStep,
      receiverPrefix,actual,agree,slot,ih]
  | stateStep x lhs pat v pos r u path q name same slot =>
    unfold Hit at slot
    simp [analyzeWith,scanUsing,Sequential.Binding.stmt,FieldLt.term,scanRoots,name,ordinary,
      priorRoot,receiverStep,aliasOp,same,slot]
  | stateEqStep x lhs pat v pos r u path q name same slot =>
    unfold Hit at slot
    simp [analyzeWith,scanUsing,Sequential.Binding.stmt,aliasTest,scanRoots,name,ordinary,
      priorRoot,receiverStep,aliasOp,same,slot]
  | stateRevStep x lhs pat v pos r u path q name same slot =>
    unfold Hit at slot
    simp [analyzeWith,scanUsing,Sequential.Binding.stmt,aliasInOrder,scanRoots,name,ordinary,
      priorRoot,receiverStep,same,slot]

/-- The actual prior initializer and guard pickers keep the same schedule. -/
theorem keep_alias {pick : Annotated.Picker}
    (hit : beforeAliasEquality pick sp ρ ss =
      some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

/-- Enabling literal-first equality preserves every earlier success exactly. -/
theorem keep_literal_alias {pick : Annotated.Picker}
    (hit : beforeLiteralAlias pick sp ρ ss =
      some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

/-- An explicit grouped annotation cannot displace any earlier success. -/
theorem keep_grouped_int {pick : Annotated.Picker}
    (hit : beforeGroupedInt pick sp ρ ss =
      some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_wrapped {pick : Annotated.Picker}
    (hit : beforeWrapped pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_locals {pick : Annotated.Picker}
    (hit : beforeLocals pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_copies {pick : Annotated.Picker}
    (hit : beforeCopies pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_copyGroups {pick : Annotated.Picker}
    (hit : beforeCopyGroups pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_groupedArithmetic {pick : Annotated.Picker}
    (hit : beforeGroupedArithmetic pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_bareArithmetic {pick : Annotated.Picker}
    (hit : beforeBareArithmetic pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_fieldArithmetic {pick : Annotated.Picker}
    (hit : beforeFieldArithmetic pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_enclosedFields {pick : Annotated.Picker}
    (hit : beforeEnclosedFields pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_nestedFields {pick : Annotated.Picker}
    (hit : beforeNestedFields pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_mixedFields {pick : Annotated.Picker}
    (hit : beforeMixedFields pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_testedFields {pick : Annotated.Picker}
    (hit : beforeTestedFields pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

theorem keep_negatedFields {pick : Annotated.Picker}
    (hit : beforeNegatedFields pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

/-- Every previous successful picker schedule retains both tables and cost. -/
theorem keep_receivers {pick : Annotated.Picker}
    (hit : beforeReceivers pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => guard_iff.mp ok) hit)

/-- A newly eligible root cannot replace an earlier successful schedule. -/
theorem keep_roots {pick : Annotated.Picker}
    (hit : beforeProjection pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound prior_root (fun ok => guard_iff.mp ok) hit)

/-- Arbitrary binder, receiver use and field spans. A syntactic hit
alone does not establish membership of the field in the state schema. -/
theorem analyze_alias {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
    (name : x.text ≠ "self") (same : u.text = x.text) :
    analyze sp ρ [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (aliasTest op r u path) q] = some (aliasMarks v r u path sp,13) := by
  have slot : Hit initializer ρ (receiverField r.base r.field r.proj) .num
      ⟨⟨[(r.proj,.number),(r.base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  rcases cmp with rfl | rfl
  · exact Steps.analyzed (.stateStep x lhs pat v pos r u path q name same slot)
  · exact Steps.analyzed (.stateEqStep x lhs pat v pos r u path q name same slot)

/-- Both equality orders share one schedule. The checker visits the
projection first and the translator retains source operand order. -/
theorem analyze_alias_equality (rev : Bool)
    (x : Ident) (lhs pat v pos : Span) (r : FieldLt) (u : Ident) (path q : Span)
    (name : x.text ≠ "self") (same : u.text = x.text) :
    analyze sp ρ [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
        .require (aliasInOrder rev .eq r u path) q] = some (aliasMarks v r u path sp,13) := by
  have slot : Hit initializer ρ (receiverField r.base r.field r.proj) .num
      ⟨⟨[(r.proj,.number),(r.base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  cases rev
  · exact Steps.analyzed (.stateEqStep x lhs pat v pos r u path q name same slot)
  · exact Steps.analyzed (.stateRevStep x lhs pat v pos r u path q name same slot)

/-- Every receiver field gets the same structural schedule regardless
of spelling. Validity must still justify the schema lookup. The suffix
sees the integer binder, including when it hides an earlier local. -/
theorem analyze_projection (b : Sequential.Binding) {base proj f ann}
    (field : b.value = .mk (.field (.mk .selfValue base) f) proj)
    (name : b.binder.text ≠ "self") (agree : Annotated.agrees .num ann)
    (rest : analyze sp (push ρ b.binder.text .num) ss = some (w,k)) :
    analyze sp ρ (Annotated.stmt b ann :: ss) =
      some ((Writes.mk [(proj,.number),(base,.state)] []).thenWrite w,max 9 (k+2)) := by
  have hit : Hit initializer ρ b.value .num
      ⟨⟨[(proj,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩ := by
    rw [field]
    rfl
  exact Steps.analyzed (.letStep b agree name (field.symm ▸ ValueRoot.projection) hit (analyze_sound rest))

/-- A grouped projection takes the same schedule with or without
an Int annotation. The field is resolved by independent validity.
Only the suffix sees the new integer in the lexical environment. -/
theorem analyze_grouped_int (x : Ident) (lhs pat base body group : Span) (f : Ident)
    (proj pos : Span) {ann} (name : x.text ≠ "self") (agree : Annotated.agrees .num ann)
    (rest : analyze sp (push ρ x.text .num) ss = some (w,k)) :
    analyze sp ρ (Annotated.stmt ⟨x,lhs,pat,scopedField base body group f proj,pos⟩ ann :: ss) =
      some ((scopedMarks base group proj).thenWrite w,max 12 (k+2)) := by
  have slot : Hit initializer ρ (receiverField base f proj) .num
      ⟨⟨[(proj,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  cases ann
  · exact Steps.analyzed (.groupedStep x lhs pat base body group f proj pos name slot (analyze_sound rest))
  · exact Steps.analyzed (.groupedIntStep x lhs pat base body group f proj pos agree name slot (analyze_sound rest))

/-- Each additional grouping uses two more translation calls.
Only the suffix sees the newly bound integer. -/
theorem analyze_wrapped (x : Ident) (lhs pat base body group : Span) (gs : Layers)
    (f : Ident) (proj pos : Span) {ann} (lim : gs.length ≤ 15)
    (name : x.text ≠ "self") (agree : Annotated.agrees .num ann)
    (rest : analyze sp (push ρ x.text .num) ss = some (w,k)) :
    analyze sp ρ (Annotated.stmt ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩ ann :: ss) =
      some ((wrappedMarks base group gs proj).thenWrite w,max (2*gs.length+12) (k+2)) := by
  have slot : Hit initializer ρ (receiverField base f proj) .num
      ⟨⟨[(proj,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  exact Steps.analyzed (.wrapStep x lhs pat base body group gs f proj pos lim agree name slot
    (analyze_sound rest))

theorem analyze_locals (x : Ident) (lhs pat base body group : Span) {b ls ps : _}
    (f : Ident) (proj pos : Span) {ann} (lim : receiverLocals base (b::ls) = some ps)
    (name : x.text ≠ "self") (agree : Annotated.agrees .num ann)
    (rest : analyze sp (push ρ x.text .num) ss = some (w,k)) :
    analyze sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss) =
      some ((localMarks group ps proj).thenWrite w,max (2*(b::ls).length+12) (k+2)) := by
  have slot : Hit initializer ρ (receiverField base f proj) .num
      ⟨⟨[(proj,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  exact Steps.analyzed (.localStep x lhs pat base body group f proj pos lim agree name slot
    (analyze_sound rest))

theorem analyze_copies (x : Ident) (lhs pat base body group : Span) {b ls ps : _}
    (f : Ident) (proj pos : Span) {ann} (lim : receiverCopies base ρ (b::ls) = some ps)
    (name : x.text ≠ "self") (agree : Annotated.agrees .num ann)
    (rest : analyze sp (push ρ x.text .num) ss = some (w,k)) :
    analyze sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss) =
      some ((copyMarks group ps proj).thenWrite w,max (2*(b::ls).length+12) (k+2)) := by
  have slot : Hit initializer ρ (receiverField base f proj) .num
      ⟨⟨[(proj,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  exact Steps.analyzed (.copyStep x lhs pat base body group f proj pos lim agree name slot
    (analyze_sound rest))

theorem analyze_groups (x : Ident) (lhs pat base body group : Span) {b ls ps extra : _}
    (f : Ident) (proj pos : Span) {ann} (lim : receiverGroups base ρ (b::ls) = some (ps,extra))
    (name : x.text ≠ "self") (agree : Annotated.agrees .num ann)
    (rest : analyze sp (push ρ x.text .num) ss = some (w,k)) :
    analyze sp ρ (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann :: ss) =
      some ((copyMarks group ps proj).thenWrite w,max (2*(b::ls).length+extra+12) (k+2)) := by
  have slot : Hit initializer ρ (receiverField base f proj) .num
      ⟨⟨[(proj,.number),(base,.state)],[]⟩,⟨[],[]⟩,2⟩ := rfl
  exact Steps.analyzed (.groupStep x lhs pat base body group f proj pos lim agree name slot
    (analyze_sound rest))

/-- The frozen action scan used typedPick for all guards. Any
initializer picker preserves that schedule, including the full one. -/
theorem keep_guards {pick : Annotated.Picker}
    (hit : scanUsing (Annotated.typedPick 16) pick sp ρ ss = some (w,k)) :
    analyzeWith pick sp ρ ss = some (w,k) :=
  Steps.analyzed (scan_sound ordinary_root (fun ok => .inl ok) hit)

theorem Plan.analyzed (plan : Plan sp ρ ss w k) : analyze sp ρ ss = some (w,k) :=
  Steps.analyzed (Plan.extend plan)

/-- Every successful local-only scan keeps its exact writes and fuel. -/
theorem keep (hit : analyzeWith (Annotated.typedPick 16) sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) :=
  Plan.analyzed (analyze_sound hit)

/-- Adding literal-first comparisons preserves the entire earlier scan. -/
theorem keep_forward (hit : analyzeWith forward sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,sumPick,pathPick,equalityPick,literalPick,less,ok]

/-- Adding equality preserves all previous syntax schedules and budgets. -/
theorem keep_less (hit : analyzeWith less sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,sumPick,pathPick,equalityPick,literalPick,ok]

/-- Prior receiver and local-only schedules retain both tables and fuel. -/
theorem keep_literal (hit : analyzeWith literalPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,sumPick,pathPick,equalityPick,ok]

/-- Exact schedule preservation includes the inferred fuel, even for
suffixes with a nonempty incoming lexical environment. -/
theorem keep_equality (hit : analyzeWith equalityPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,sumPick,pathPick,ok]

/-- Every successful path/projection plan keeps its exact writes and fuel. -/
theorem keep_path (hit : analyzeWith pathPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,sumPick,ok]

/-- Receiver-first arithmetic preserves all prior schedules, including
the computed-left route, for any incoming context. -/
theorem keep_sum (hit : analyzeWith sumPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,orderedPick,ok]

/-- Every previous plan retains its schedule and fuel in any incoming scope. -/
theorem keep_ordered (hit : analyzeWith orderedPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,receiverPick,ok]

/-- Arithmetic-first equality preserves every earlier successful scan exactly. -/
theorem keep_receiver (hit : analyzeWith receiverPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,arithmeticPick,ok]

/-- The two-tree fallback leaves all previous successful plans unchanged. -/
theorem keep_arithmetic (hit : analyzeWith arithmeticPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,bothPick,ok]

/-- Preserve both the exact writes and the sufficient fuel of every previous scan. -/
theorem keep_both (hit : analyzeWith bothPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  unfold Hit at ok ⊢
  apply keep_field_pick
  rw [fieldPick,ok]

/-- Adding nested annotations preserves all previous writes and fuel. -/
theorem keep_groups (hit : analyzeWith groupPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  apply keep_pick (ρ := ρ) (e := e) (j := j) (a := a)
  exact picker_keep (ρ := ρ) (e := e) (j := j) (a := a) mixed_keep
    (picker_keep (ρ := ρ) (e := e) (j := j) (a := a) inner_keep ok)

/-- Every prior annotated integer plan has the same writes and budget. -/
theorem keep_inner (hit : analyzeWith innerPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  intro ρ e j a ok
  apply keep_pick (ρ := ρ) (e := e) (j := j) (a := a)
  exact picker_keep (ρ := ρ) (e := e) (j := j) (a := a) mixed_keep ok

/-- The new fallback preserves all successful mixed scans exactly. -/
theorem keep_mixed (hit : analyzeWith mixedPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_pick ok

/-- Adding negation leaves every successful receiver scan unchanged. -/
theorem keep_field (hit : analyzeWith fieldPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_field_pick ok

/-- All previous negation plans retain their exact writes and sufficient fuel. -/
theorem keep_neg (hit : analyzeWith negPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_neg_pick ok

/-- Preserve every prior successful conjunction scan, including its budget. -/
theorem keep_join (hit : analyzeWith joinPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_join_pick ok

/-- Grouping preserves every successful equality scan and its exact budget. -/
theorem keep_equal (hit : analyzeWith equalPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_equal_pick ok

theorem keep_grouped (hit : analyzeWith groupedPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_grouped_pick ok

theorem keep_bound (hit : analyzeWith boundPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_bound_pick ok

theorem keep_leaf (hit : analyzeWith leafPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_leaf_pick ok

theorem keep_operator (hit : analyzeWith operatorPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_operator_pick ok

theorem keep_comparison (hit : analyzeWith comparisonPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_comparison_pick ok

theorem keep_nested (hit : analyzeWith nestedPick sp ρ ss = some (w,k)) :
    analyze sp ρ ss = some (w,k) := by
  apply Steps.analyzed
  apply Steps.map (analyze_sound hit)
  exact fun ok => keep_nested_pick ok

private theorem outside {stmt} (act : h.2.kind = .action)
    (body : h.2.body = .mk (stmt :: ss) (.mk .selfValue sp) outer) : ¬ Guarded.Prior h := by
  intro old
  obtain ⟨form⟩ := Guarded.prior_action old act
  cases form with
  | visit v =>
    cases v with
    | predicate fn => cases fn.symm.trans act
    | receiver _ _ eq | parameter _ eq => rw [eq] at body; cases body
  | comparison _ u => cases u.fn.symm.trans act
  | literal _ _ eq | binding _ _ eq | copy _ _ _ eq => rw [eq] at body; cases body

private theorem ok_bind {α β : Type} {x : α} {f : α → Except Check.Diag β} :
    (Except.ok x >>= f) = f x := rfl

/-- The action dispatchers take the same ordinary let path for a
grouped projection. This says nothing about field eligibility. -/
private def BindRoot (e : SExpr) : Prop :=
  ValueRoot e ∨ ∃ base f p, e = .mk (.field base f) p

private theorem bind_step (b : Sequential.Binding) {t j ann lit negLit d}
    (scope : PlainScope (inScope sc st)) (agree : Annotated.agrees j ann)
    (ordinary : BindRoot b.value)
    (run : (exprAt (d+1) b.value (ann.map fun _ => checkTy j)).run (inScope sc st) =
      .ok ({ty := checkTy j,lit,negLit},inScope sc t)) :
    (stepStmtAt (d+2) (Annotated.stmt b ann)).run (inScope sc st) =
      .ok ((),inScope ((b.binder.text,checkTy j,.none) :: sc) t) := by
  have resolve : (ann.mapM (tyAt (d+1))).run (inScope sc st) =
      .ok (ann.map (fun _ => checkTy j),inScope sc st) := by
    rcases Annotated.shape agree with rfl | ⟨x,p,u,rfl⟩
    · rfl
    change (tyAt (d+1) _ >>= fun v => pure (some v)).run _ = _
    rw [StateT.run_bind,Annotated.resolve scope j x p u d]
    rfl
  rcases b with ⟨x,l,p,v,q⟩
  dsimp only at ordinary run ⊢
  rcases ordinary with ordinary | ⟨_,_,_,rfl⟩
  case' inl => cases ordinary
  all_goals unfold Annotated.stmt <;> rw [stepStmtAt] <;>
    simp only [Expr.k,StateT.run_bind,resolve,ok_bind] <;>
    rw [actionCallAt] <;>
    simp only [Expr.k,StateT.run_pure,pure_bind,StateT.run_bind,run,ok_bind] <;>
    rw [letPatternAt] <;> simp [pathText,Check.bind,StateT.run_modify] <;> rfl

/-- The terminal self read is made with the accumulated action scope
still on the stack. Only the enclosing stepBlock pops that scope. -/
private theorem self_step {key d} (leaf : StateLeaf st id key .selfValue st)
    (fr : FreshType st key sp) :
    (stepAt (d+5) (.mk .selfValue sp) (.def_ id)).run st =
      .ok ((),saveType st key sp (.def_ id)) := by
  have run : (exprAt (d+4) (.mk .selfValue sp) (some (.def_ id))).run st =
      .ok ({ty := .def_ id},saveType st key sp (.def_ id)) := by
    rw [exprAt,StateT.run_bind,state_inner d leaf fr,ok_bind]
    have no : needsCoerce (.def_ id) (.def_ id) = false := by
      rw [needsCoerce.eq_def,ite_eq_left (record_refl id).1]
    simp [expectedV,Expr.k,expectTy,compatible_self,no,coerce,StateT.run_bind,
      StateT.run_get,pure_bind]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl
  rw [stepAt]
  simp only [Expr.k]
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run]
  rfl

private def walk (id : Nat) (ss : List SStmt) (sp : Span) : Check.M Unit := do
  for stmt in ss do stepStmtAt 99999 stmt
  stepAt 99999 (.mk .selfValue sp) (.def_ id)

private theorem walk_cons {sc' t u stmt}
    (visit : (stepStmtAt 99999 stmt).run (inScope sc st) = .ok ((),inScope sc' t))
    (rest : (walk id ss sp).run (inScope sc' t) = .ok ((),u)) :
    (walk id (stmt :: ss) sp).run (inScope sc st) = .ok ((),u) := by
  simp only [walk,List.forIn_cons,StateT.run_bind,visit,ok_bind,StateT.run_pure,pure_bind] at rest ⊢
  exact rest

private theorem save_inner {d : Nat} {e : _root_.Surface.Expr} {want : Option Check.Ty}
    {st t : St} {v : V} {key : String}
    (fresh : FreshType t key e.sp)
    (run : (exprBodyAt d e want).run st = .ok (v, t)) :
    (exprInnerAt (d + 1) e want).run st = .ok (v, saveType t key e.sp v.ty) := by
  rw [exprInnerAt]
  dsimp only
  rw [StateT.run_bind, run, ok_bind]
  cases syn : t.synthetic <;>
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, pure_bind,
      fresh.record, fresh.mono, fresh.within, syn, Bool.false_or, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Check.unit,
      fresh.span, fresh.instanceKey, saveType] <;> rfl
/-- Every additional block enters one empty scope, checks the entire
inner receiver, pops the scope and only then saves its own state type. -/
private theorem wrap_run {base gs d}
    (slots : Ready s (view h) id st (wrapTypes base gs)) :
    (exprAt (d+4*gs.length+4) (wrapSelf base gs) none).run st =
      .ok ({ty := .def_ id},save id (headerKey (view h)) st (wrapTypes base gs)) := by
  induction gs generalizing st with
  | nil => exact state_value_ok d (slots.self rfl) slots.cons.1
  | cons bg gs ih =>
    obtain ⟨b,g⟩ := bg
    rw [wrapTypes] at slots
    let n := d + 4*gs.length + 4
    let t := save id (headerKey (view h)) st (wrapTypes base gs)
    have ready : Scoped s (view h) id st (wrapTypes base gs) [] := ⟨slots.cons.2,by simp⟩
    obtain ⟨u,r,exit⟩ := ready.block_tail (d := n) (e := wrapSelf base gs) (want := none) b
    have inner : (exprInnerAt (n+3) (.mk (.block (.mk [] (wrapSelf base gs) b)) g) none).run st =
        .ok ({ty := .def_ id},saveType t (headerKey (view h)) g (.def_ id)) := by
      apply save_inner slots.cons.1
      rw [exprBodyAt] <;> try solve | simp
      exact exit _ (ih r.1)
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc,wrapSelf,exprAt,StateT.run_bind,inner]
    rfl

private theorem grouped_run {base body group gs f proj d want}
    (arg : want = none ∨ want = some Check.Ty.int)
    (ok : Resolved s h ρ (receiverField base f proj) .num a)
    (slots : Ready s (view h) id st (wrappedMarks base group gs proj).types) :
    (exprAt (d+4*gs.length+11) (wrappedField base body group gs f proj) want).run st =
      .ok ({ty := .int},save id (headerKey (view h)) st (wrappedMarks base group gs proj).types) := by
  let key := headerKey (view h)
  let v := save id key st ((group,.state) :: wrapTypes base gs)
  have run : (exprAt (d+4*gs.length+8)
      (.mk (.block (.mk [] (wrapSelf base gs) body)) group) none).run st =
      .ok ({ty := .def_ id},v) := by
    have sub := wrap_run (d := d) (base := base) (gs := (body,group) :: gs) slots.cons.2
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc] at sub
    exact sub
  have layout : Scalar s id v := (Ready.append (qs := []) slots.cons.2).2.scalar
  have table := receiver_slot ok layout
  obtain ⟨lt,atId⟩ := Array.getElem?_eq_some_iff.mp table
  refine (fresh_int_step (e := wrappedField base body group gs f proj) (d := d+4*gs.length+8)
    (t := v) (lit := none) (negLit := none) slots.cons.1 (by simp [wrappedField,Expr.k]) arg ?_).1
  rcases arg with rfl | rfl <;> rw [wrappedField,exprBodyAt] <;> try solve | simp
  all_goals
    simp only [Expr.k,StateT.run_bind,run,ok_bind,structFields,defOf,StateT.run_get,
      StateT.run_pure,pure_bind,getElem!_pos v.types id lt,atId,List.find?_cons,beq_self_eq_true]
    simp only [layout.concrete,Std.HashMap.getD_empty]
    rfl

private theorem grouped_stmt (x : Ident) (lhs pat base body group : Span) (gs : Layers) (f : Ident)
    (proj pos : Span) {ann} (lim : gs.length ≤ 15) (agree : Annotated.agrees .num ann)
    (scope : PlainScope (inScope sc st))
    (slot : Resolved s h ρ (receiverField base f proj) .num a)
    (ready : Ready s (view h) id (inScope sc st) (wrappedMarks base group gs proj).types) :
    (stepStmtAt 99999 (Annotated.stmt ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩ ann)).run
      (inScope sc st) = .ok ((),inScope ((x.text,.int,.none) :: sc)
        (save id (headerKey (view h)) st (wrappedMarks base group gs proj).types)) := by
  have arg : (ann.map fun _ => checkTy .num) = none ∨
      (ann.map fun _ => checkTy .num) = some Check.Ty.int := by cases ann <;> simp [checkTy]
  have run := grouped_run (body := body) (gs := gs) (d := 99987 - 4*gs.length) arg slot ready
  rw [Nat.sub_add_cancel (show 4*gs.length ≤ 99987 by omega)] at run
  have kept : save id (headerKey (view h)) (inScope sc st) (wrappedMarks base group gs proj).types =
      inScope sc (save id (headerKey (view h)) st (wrappedMarks base group gs proj).types) :=
    write_under id (headerKey (view h)) sc st (wrappedMarks base group gs proj).types []
  rw [kept] at run
  exact bind_step ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩
    (d := 99997) scope agree (.inr ⟨_,_,_,rfl⟩) run

/-- Siblings use the same checker depth. No inner binding or local
resolution escapes the block, including when names are repeated. -/
private theorem Prefix.visit {f base level extra δ proj} (ok : Prefix f base ρ ss w extra)
    (slot : Resolved s h δ (receiverField base f proj) .num a)
    (loc : Syntax.SuffixAt level p ss (.mk .selfValue base))
    (plain : PlainScope st) (ready : Ready s (view h) id st w.types)
    (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) w) (d : Nat) (room : 95 ≤ d) :
    ∃ out, (visitAt (d+4) none ss (.mk .selfValue base)).run (inScope sc st) =
      .ok ({ty := .def_ id},inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | done =>
    have slots := under ready sc
    have run := state_value_ok d (slots.self rfl) slots.cons.1
    refine ⟨sc,?_⟩
    rw [← write_under]
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ ss u v ann n agree init small _ ih =>
    obtain ⟨l,_,_,_,r⟩ := location (b := b) loc
    have slots : Lookup.Slots (Fusion.access h ρ) s (view h) id (inScope sc st) (u.marks.thenWrite v) :=
      ⟨under ready _,reads⟩
    obtain ⟨before,after⟩ := slots.seq
    have arg : (ann.map fun _ => checkTy .num) = none ∨
        (ann.map fun _ => checkTy .num) = some (checkTy .num) := by cases ann <;> simp
    have inner : PlainScope (inScope sc st) := ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩
    obtain ⟨_,_,run⟩ := (init.resolve slot).run l inner before (d := d+1) (by omega) arg
    rw [write_under] at run after
    have fresh : Ready s (view h) id st (v.types ++ u.marks.types) := ready
    obtain ⟨out,tail⟩ := ih r (sc := (b.binder.text,checkTy .num,.none) :: sc)
      (scope_write plain _ _ _ _) (fresh.locals u.marks.names).append.2
      (fun y m => push_access (after.2 y m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visit_cons b plain agree run tail

private theorem local_run {base body group b ls ps extra f proj d want}
    (steps : receiverNumbers f base ρ (b::ls) = some (ps,extra)) (plain : PlainScope st)
    (loc : Syntax.Located p (localField base body group (b::ls) f proj)) (room : 95 ≤ d)
    (arg : want = none ∨ want = some Check.Ty.int)
    (ok : Resolved s h ρ (receiverField base f proj) .num a)
    (slots : Lookup.Slots (Fusion.access h ρ) s (view h) id st (copyMarks group ps proj)) :
    (exprAt (d+11) (localField base body group (b::ls) f proj) want).run st =
      .ok ({ty := .int},write id (headerKey (view h)) st (copyMarks group ps proj).types ps.names) := by
  let key := headerKey (view h)
  let t := write id key st ps.types ps.names
  let v := write id key st ((group,.state) :: ps.types) ps.names
  obtain ⟨_,_,_,_,inside⟩ := loc.tight.projection.1.suffix
  unfold copyMarks at slots
  obtain ⟨projFresh,innerSlots⟩ := slots.mark
  obtain ⟨groupFresh,fresh⟩ := innerSlots.mark
  have run : (exprAt (d+8)
      (.mk (.block (.mk (b::ls) (.mk .selfValue base) body)) group) none).run st =
      .ok ({ty := .def_ id},v) := by
    obtain ⟨_,visited⟩ := (prefix_ok steps).visit ok (sc := []) inside plain fresh.1 fresh.2 d room
    have inner : (exprInnerAt (d+7)
        (.mk (.block (.mk (b::ls) (.mk .selfValue base) body)) group) none).run st =
        .ok ({ty := .def_ id},saveType t key group (.def_ id)) := by
      apply save_inner groupFresh
      rw [exprBodyAt] <;> try solve | simp
      exact Nested.pop visited
    rw [exprAt,StateT.run_bind,inner]
    rfl
  have layout : Scalar s id v := (Ready.append (qs := []) (innerSlots.1.locals ps.names)).2.scalar
  have table := receiver_slot ok layout
  obtain ⟨lt,atId⟩ := Array.getElem?_eq_some_iff.mp table
  refine (fresh_int_step (e := localField base body group (b::ls) f proj) (d := d+8)
    (t := v) (lit := none) (negLit := none) projFresh (by simp [localField,Expr.k]) arg ?_).1
  rcases arg with rfl | rfl <;> rw [localField,exprBodyAt] <;> try solve | simp
  all_goals
    simp only [Expr.k,StateT.run_bind,run,ok_bind,structFields,defOf,StateT.run_get,
      StateT.run_pure,pure_bind,getElem!_pos v.types id lt,atId,List.find?_cons,beq_self_eq_true]
    simp only [layout.concrete,Std.HashMap.getD_empty]
    rfl

private theorem local_stmt (x : Ident) (lhs pat base body group : Span) {b ls ps extra : _} (f : Ident)
    (proj pos : Span) {ann} (steps : receiverNumbers f base ρ (b::ls) = some (ps,extra)) (agree : Annotated.agrees .num ann)
    (loc : Syntax.Located p (localField base body group (b::ls) f proj))
    (scope : PlainScope (inScope sc st))
    (slot : Resolved s h ρ (receiverField base f proj) .num a)
    (ready : Lookup.Slots (Fusion.access h ρ) s (view h) id (inScope sc st) (copyMarks group ps proj)) :
    (stepStmtAt 99999 (Annotated.stmt ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ ann)).run
      (inScope sc st) = .ok ((),inScope ((x.text,.int,.none) :: sc)
        (write id (headerKey (view h)) st (copyMarks group ps proj).types ps.names)) := by
  have arg : (ann.map fun _ => checkTy .num) = none ∨
      (ann.map fun _ => checkTy .num) = some Check.Ty.int := by cases ann <;> simp [checkTy]
  have run := local_run (body := body) (d := 99987) steps scope loc (by decide) arg slot ready
  rw [write_under] at run
  exact bind_step ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩
    (d := 99997) scope agree (.inr ⟨_,_,_,rfl⟩) run

private theorem receiver_bind (x : Ident) (lhs pat pos : Span) {v : SExpr} {ty t}
    (shape : v.k = .selfValue ∨ ∃ e f, v.k = .field e f)
    (run : (exprAt 99998 v none).run (inScope sc st) =
      .ok ({ty := ty},inScope sc t)) :
    (stepStmtAt 99999 (Sequential.Binding.mk x lhs pat v pos).stmt).run (inScope sc st) =
      .ok ((),inScope ((x.text,ty,.none) :: sc) t) := by
  cases v
  simp only [Expr.k] at shape
  rcases shape with rfl | ⟨_,_,rfl⟩ <;>
    unfold Sequential.Binding.stmt <;> rw [stepStmtAt] <;>
    simp only [Expr.k,Option.mapM,StateT.run_bind,pure_bind] <;>
    rw [actionCallAt] <;>
    simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run,ok_bind] <;>
    rw [letPatternAt] <;> simp [pathText,Check.bind,StateT.run_modify] <;> rfl

private theorem alias_guard (rev : Bool) {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (x u : Ident) (path q : Span) (r : FieldLt)
    (same : u.text = x.text)
    (ok : Resolved s h ρ (receiverField r.base r.field r.proj) .num a)
    (loc : Syntax.Located p (aliasInOrder rev op r u path))
    (ready : Ready s (view h) id st r.marks) :
    let scope := (x.text,Check.Ty.def_ id,Check.Opaque.none) :: sc
    (stepStmtAt 99999 (.require (aliasInOrder rev op r u path) q)).run (inScope scope st) =
      .ok ((),inScope scope (write id (headerKey (view h)) st r.marks [(path,u.text)])) := by
  intro scope
  let t := inScope scope st
  let key := headerKey (view h)
  have head : StateLeaf t id key (.path ⟨[u],path⟩) (saveLocal t key path u.text) :=
    .param u path (by simp [t,inScope,scope,same])
  have a := under ready scope
  let noted := saveLocal t key path u.text
  let lhs := saveType (saveType noted key r.base (.def_ id)) key r.proj .int
  have slots := a.locals [(path,u.text)]
  have run : (exprAt 99998 (aliasInOrder rev op r u path) (some .bool)).run t =
      .ok ({ty := .bool}, r.written id noted key) := by
    have sep : r.base.hi < r.proj.hi := by
      cases rev
      · exact loc.binary.1.projection.2
      · exact loc.binary.2.1.projection.2
    have left := projection_ok 99985 r.field (ty := .int) head (receiver_slot ok a.scalar)
      (by simp) (a.fresh (r.base,.state) (by simp [FieldLt.marks]))
      (a.fresh (r.proj,.number) (by simp [FieldLt.marks])) sep
    have right := int_pair_rhs 99989 (st := lhs) (sp := r.rhs) (key := key) r.value
      slots.cons.2.cons.1 (noted.plainFields.getD (id, r.field.text) .none)
    let field := Expr.mk (.field (.mk (.path ⟨[u],path⟩) r.base) r.field) r.proj
    let lit := Expr.mk (.int r.value) r.rhs
    let fv : V := {ty := .int, plain := noted.plainFields.getD (id, r.field.text) .none}
    let iv : V := {ty := .int, lit := some r.value}
    have pair : (pairAt 99993 (if rev then lit else field) (if rev then field else lit)).run t =
        .ok ((if rev then (iv,fv) else (fv,iv)), saveType lhs key r.rhs .int) := by
      cases rev
      · rw [pairAt]
        simp only [untypedLiteral, Check.needsContext, show checkDepth = 99999 + 1 from rfl,
          needsContextAt, Expr.k, StateT.run_bind, pure_bind, Bool.false_and, field, lit, fv, iv,
          Bool.false_eq_true, ↓reduceIte, left, ok_bind, noted, lhs] at right ⊢
        rw [right]
      · have literal : (exprAt 99992 lit none).run lhs =
            .ok (iv, saveType lhs key r.rhs .int) := by
          refine (fresh_int_step (d := 99989) (e := lit) (t := lhs) (key := key)
            (lit := some r.value) (negLit := none) slots.cons.2.cons.1
            (by simp [lit,Expr.k]) (.inl rfl) ?_).1
          unfold lit
          rw [exprBodyAt] <;> try simp
          rfl
        have sib : siblingTy .int = .int := by rw [siblingTy.eq_def]
        have no : needsCoerce .int .int = false := by
          rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
        rw [pairAt]
        simp only [field,lit,iv,fv,untypedLiteral,Check.needsContext,show checkDepth = 99999 + 1 from rfl,
          needsContextAt,Expr.k,StateT.run_bind,pure_bind,Bool.not_false,Bool.true_and,
          Bool.false_eq_true,↓reduceIte,left,ok_bind,isBv,noted,lhs] at literal ⊢
        rw [literal,ok_bind]
        simp only [pairCheckedV,sib,expectTy,compatible_self,no,Bool.false_or,Bool.false_eq_true,↓reduceIte]
        rfl
    have sp : (aliasInOrder rev op r u path).sp = r.root := by cases rev <;> rfl
    change _ = Except.ok (({ty := .bool} : V), saveType (saveType lhs key r.rhs .int) key r.root .bool)
    rw [← sp]
    refine (fresh_bool_step (d := 99995) (e := aliasInOrder rev op r u path)
      (t := saveType lhs key r.rhs .int) (key := key) (by rw [sp]; exact slots.cons.1)
      (by cases rev <;> simp [aliasInOrder,aliasTest,Expr.k]) (.inr rfl) ?_).1
    cases rev <;> simp only [aliasInOrder,aliasTest,field,lit,iv,fv,Bool.false_eq_true,↓reduceIte] at pair ⊢
    all_goals
      rw [exprBodyAt.eq_def]
      simp only [Expr.k]
      rcases cmp with rfl | rfl <;> simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
    all_goals
      simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
      rw [binaryValuesAt]
      rfl
  rw [← write_under,stepStmtAt]
  rw [StateT.run_bind,run]
  rfl

private theorem alias_walk (rev : Bool) {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (x : Ident) (lhs pat v pos : Span) (r : FieldLt)
    (u : Ident) (path q : Span) (same : u.text = x.text)
    (ok : Resolved s h ρ (receiverField r.base r.field r.proj) .num a)
    (loc : Syntax.Located p (aliasInOrder rev op r u path))
    (ready : Ready s (view h) id st (aliasMarks v r u path sp).types) :
    let w := aliasMarks v r u path sp
    ∃ out, (walk id [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
      .require (aliasInOrder rev op r u path) q] sp).run (inScope sc st) =
      .ok ((),inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  obtain ⟨first,after⟩ := ready.append
  obtain ⟨second,_⟩ := after.append
  have last := (after.locals [(path,u.text)]).append.2
  let scope := (x.text,Check.Ty.def_ id,Check.Opaque.none) :: sc
  have slots := under last scope
  refine ⟨scope,?_⟩
  simp only [aliasMarks,Writes.thenWrite,write_append]
  have start := under first sc
  have init := state_value_ok 99994 (start.self rfl) start.cons.1
  have kept : saveType (inScope sc st) (headerKey (view h)) v (.def_ id) =
      inScope sc (saveType st (headerKey (view h)) v (.def_ id)) :=
    write_under id (headerKey (view h)) sc st [(v,.state)] []
  rw [kept] at init
  refine walk_cons (receiver_bind x lhs pat pos (.inl rfl) init) (walk_cons
    (alias_guard rev cmp x u path q r same ok loc second) ?_)
  simp only [walk,List.forIn_nil,pure_bind]
  conv => rhs; rw [← write_under]
  exact self_step (d := 99994) (slots.self rfl) slots.cons.1

private theorem walk_ok (plan : Steps (Resolved s h) sp ρ ss w k) (loc : Suffix p ss (.mk .selfValue sp))
    (small : k ≤ 768) (plain : PlainScope st)
    (ready : Ready s (view h) id st w.types)
    (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) w) :
    ∃ out, (walk id ss sp).run (inScope sc st) =
      .ok ((),inScope out (write id (headerKey (view h)) st w.types w.names)) := by
  have inner {t : St} (scope : PlainScope t) (xs) : PlainScope (inScope xs t) :=
    ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩
  have splitSlots {ρ st sc} {u v : Writes} (ready : Ready s (view h) id st (v.types ++ u.types))
      (reads : Lookup.Present (Fusion.access h ρ) id (inScope sc st) (u.thenWrite v)) :=
    Lookup.Slots.seq (s := s) (h := view h) (req := Fusion.access h ρ) (u := u) (v := v)
      (id := id) (st := inScope sc st) ⟨under ready _,reads⟩
  induction plan generalizing p st sc with
  | done =>
    refine ⟨sc,?_⟩
    rw [← write_under]
    simp only [walk,List.forIn_nil,pure_bind]
    have slots := under ready sc
    exact self_step (d := 99994) (slots.self rfl) (slots.fresh _ (.head _))
  | @requireStep _ c q _ a _ _ ok _ ih =>
    obtain ⟨kind,pos⟩ := c
    obtain ⟨l,_,_,_,r⟩ := SuffixAt.require loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    obtain ⟨_,_,run⟩ := (guard_resolved ok).run l (inner plain sc) before
      (d := 99995) (want := some .bool) (by omega) (.inr rfl)
    rw [write_under] at run after
    have stmt : (stepStmtAt (99998+1) (.require (.mk kind pos) q)).run (inScope sc st) =
        .ok ((),inScope sc (write id (headerKey (view h)) st a.marks.types a.marks.names)) := by
      rw [stepStmtAt]
      simp only [StateT.run_bind,run]
      rfl
    have fresh : Ready s (view h) id st (_ ++ a.marks.types) := ready
    obtain ⟨out,rest⟩ := ih r (by omega) (Annotated.scope_write plain _ _ _ _)
      ((fresh.locals a.marks.names).append.2) after.2
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact walk_cons stmt rest
  | @letStep b _ j _ a _ _ ann agree _ ordinary ok _ ih =>
    obtain ⟨l,_,_,_,r⟩ := Annotated.location (b := b) loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    have arg : (ann.map fun _ => checkTy j) = none ∨
        (ann.map fun _ => checkTy j) = some (checkTy j) := by cases ann <;> simp
    obtain ⟨_,_,run⟩ := ok.run l (inner plain sc) before (d := 99995) (by omega) arg
    rw [write_under] at run after
    have stmt := bind_step b (d := 99997) (inner plain sc) agree (.inl ordinary) run
    have fresh : Ready s (view h) id st (_ ++ a.marks.types) := ready
    obtain ⟨out,rest⟩ := ih r (by omega) (Annotated.scope_write plain _ _ _ _)
      ((fresh.locals a.marks.names).append.2)
      (sc := (b.binder.text,checkTy j,.none) :: sc)
      (fun x m => Sorted.push_access (after.2 x m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact walk_cons stmt rest
  | groupedStep x lhs pat base body group f proj pos _ slot _ ih
  | groupedIntStep x lhs pat base body group f proj pos _ _ slot _ ih =>
    obtain ⟨_,_,_,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,scopedField base body group f proj,pos⟩) loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    rw [write_under] at after
    obtain ⟨out,rest⟩ := ih r (by omega)
      (Annotated.scope_write plain id (headerKey (view h)) (scopedMarks base group proj).types [])
      ready.append.2 (sc := (x.text,.int,.none) :: sc)
      (fun y m => Sorted.push_access (after.2 y m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    refine walk_cons (grouped_stmt x lhs pat base body group [] f proj pos (by decide) ?_
      (inner plain sc) slot before.1) rest
    first | assumption | rfl
  | wrapStep x lhs pat base body group gs f proj pos lim agree _ slot _ ih =>
    obtain ⟨_,_,_,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩) loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    rw [write_under] at after
    obtain ⟨out,rest⟩ := ih r (by omega)
      (Annotated.scope_write plain id (headerKey (view h)) (wrappedMarks base group gs proj).types [])
      ready.append.2 (sc := (x.text,.int,.none) :: sc)
      (fun y m => Sorted.push_access (after.2 y m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    refine walk_cons (grouped_stmt x lhs pat base body group gs f proj pos lim agree
      (inner plain sc) slot before.1) rest
  | @localStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ lim agree _ slot _ ih =>
    obtain ⟨l,_,_,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    rw [write_under] at after
    obtain ⟨out,rest⟩ := ih r (by omega)
      (Annotated.scope_write plain id (headerKey (view h)) (localMarks group ps proj).types [])
      ready.append.2 (sc := (x.text,.int,.none) :: sc)
      (fun y m => Sorted.push_access (after.2 y m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    refine walk_cons (local_stmt x lhs pat base body group f proj pos (field_keep f (group_keep (copy_keep lim))) agree l
      (inner plain sc) slot before) rest
  | @copyStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ lim agree _ slot _ ih =>
    obtain ⟨l,_,_,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    rw [write_under] at after
    obtain ⟨out,rest⟩ := ih r (by omega)
      (Annotated.scope_write plain id (headerKey (view h)) (copyMarks group ps proj).types ps.names)
      (ready.locals ps.names).append.2 (sc := (x.text,.int,.none) :: sc)
      (fun y m => Sorted.push_access (after.2 y m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    refine walk_cons (local_stmt x lhs pat base body group f proj pos (field_keep f (group_keep lim)) agree l
      (inner plain sc) slot before) rest
  | @groupStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ lim agree _ slot _ ih
  | @fieldStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ lim agree _ slot _ ih =>
    have actual : receiverNumbers f base γ (b::ls) = some (ps,extra) := by first | exact field_keep f lim | exact lim
    obtain ⟨l,_,_,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    obtain ⟨before,after⟩ := splitSlots ready reads
    rw [write_under] at after
    obtain ⟨out,rest⟩ := ih r (by omega)
      (Annotated.scope_write plain id (headerKey (view h)) (copyMarks group ps proj).types ps.names)
      (ready.locals ps.names).append.2 (sc := (x.text,.int,.none) :: sc)
      (fun y m => Sorted.push_access (after.2 y m))
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    refine walk_cons (local_stmt x lhs pat base body group f proj pos actual agree l
      (inner plain sc) slot before) rest
  | stateStep x lhs pat v pos r u path q _ same slot =>
    obtain ⟨_,_,_,_,rest⟩ := binding_location (b := ⟨x,lhs,pat,.mk .selfValue v,pos⟩) loc
    exact alias_walk false (.inl rfl) x lhs pat v pos r u path q same slot (SuffixAt.require rest).1 ready
  | stateEqStep x lhs pat v pos r u path q _ same slot =>
    obtain ⟨_,_,_,_,rest⟩ := binding_location (b := ⟨x,lhs,pat,.mk .selfValue v,pos⟩) loc
    exact alias_walk false (.inr rfl) x lhs pat v pos r u path q same slot (SuffixAt.require rest).1 ready
  | stateRevStep x lhs pat v pos r u path q _ same slot =>
    obtain ⟨_,_,_,_,rest⟩ := binding_location (b := ⟨x,lhs,pat,.mk .selfValue v,pos⟩) loc
    exact alias_walk true (.inr rfl) x lhs pat v pos r u path q same slot (SuffixAt.require rest).1 ready

private theorem checkResolved (plan : Steps (Resolved s h) sp empty ss w k) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (small : k ≤ 768)
    (ready : Ready s h id st w.types) (plain : PlainScope st) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have shifted : Ready s (view h) id st w.types := by
    refine ⟨ready.scalar,?_,ready.distinct,?_⟩
    · rw [CompareGuards.key]
      exact fun _ => ready.self has
    · rw [CompareGuards.key]
      exact ready.fresh
  obtain ⟨sc,run⟩ := walk_ok plan loc small plain shifted (sc := [])
    (fun _ _ => ⟨by simp [LinkTail.access,empty],by simp [empty],fun _ bad => by contradiction⟩)
  rw [CompareGuards.key] at run
  change (Check.scope (walk id ss sp)).run st = _
  rw [arm_scope]
  unfold inScope at run
  rw [run]
  rfl

theorem Plan.check (plan : Plan sp empty ss w k) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (small : k ≤ 768)
    (ready : Ready s h id st w.types) (plain : PlainScope st) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) :=
  checkResolved (Steps.map plan fun ok => .prior ok) loc has small ready plain

private def renderAt (Γ : TyEnv) (cx : Cx) (ss : List SStmt) (sp : Span) (fuel : Nat) :=
  trBlockA fuel .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) ss (.mk .selfValue sp)

private theorem render_receiver_bind (x : Ident) (lhs pat pos : Span) {v : SExpr} {d : Nat}
    (shape : v.k = .selfValue ∨ ∃ e f, v.k = .field e f)
    {value : Tm .empty Γ .int} {t}
    (init : tr d .empty Γ cx v = .ok ⟨.int,value⟩)
    (rest : renderAt (Γ.extend (cx.name x.text) .int) (cx.bind x.text)
      ss sp (d+1) = .ok t) :
    ∃ y, renderAt Γ cx ((Sequential.Binding.mk x lhs pat v pos).stmt :: ss) sp (d+3) = .ok y := by
  refine ⟨(Alg.act .empty .int).letAct (cx.name x.text) value t,?_⟩
  unfold renderAt at rest ⊢
  cases v
  simp only [Expr.k] at shape
  rcases shape with rfl | ⟨_,_,rfl⟩ <;>
    unfold Sequential.Binding.stmt <;> rw [trBlockA.eq_def] <;>
    simp only [trLet,calledAction,trLetValue,init,Bind.bind,Except.bind,rest] <;> rfl

private theorem render_wrap (env : DualTail.Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (base : Span) (gs : Layers) (d : Nat) :
    tr (d+2*gs.length+2) .empty Γ cx (wrapSelf base gs) =
      .ok ⟨.int,⟨.var "self",.var env.base.state⟩⟩ := by
  induction gs with
  | nil =>
    exact env.base.base (ref := .receiver) rfl (by simp [FieldCopy.Base.paths])
      plain (by simp [Names,FieldCopy.Base.paths]) d base
  | cons bg gs ih =>
    obtain ⟨b,g⟩ := bg
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc,wrapSelf,tr,plain.want]
    change trBlock (d+2*gs.length+3) .empty Γ cx [] _ = _
    rw [trBlock.eq_def]
    exact ih

private theorem render_group {base body group gs f proj}
    (ok : Resolved s h ρ (receiverField base f proj) .num a)
    (env : DualTail.Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (seen : Seen id cx (wrappedMarks base group gs proj)) (d : Nat) :
    ∃ t : Tm .empty Γ .int, tr (d+2*gs.length+6) .empty Γ cx (wrappedField base body group gs f proj) =
      .ok ⟨.int,t⟩ := by
  have value : tr (d+2*gs.length+4) .empty Γ cx
      (.mk (.block (.mk [] (wrapSelf base gs) body)) group) =
      .ok ⟨.int,⟨.var "self",.var env.base.state⟩⟩ := by
    have sub := render_wrap env plain base ((body,group)::gs) d
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc] at sub
    exact sub
  exact ⟨_,Witness.Action.project_field (d+2*gs.length+4) proj (field := f)
    ⟨plain,receiver_slot ok scalar⟩ rfl (seen.1 _ (.tail _ (.head _))) value⟩

private theorem Prefix.translate {f base level extra δ proj} (ok : Prefix f base ρ ss w extra)
    (slot : Resolved s h δ (receiverField base f proj) .num a)
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st) (sub : Inside outer p)
    (loc : Syntax.SuffixAt level p ss (.mk .selfValue base))
    (safe : ∀ q, Inside outer q → bvAt cx q = none) (seen : Seen id cx w)
    (fuel : Nat) (room : 2*ss.length+extra+3 ≤ fuel) :
    ∃ t : Tm .empty Γ .int, trBlock fuel .empty Γ cx ss (.mk .selfValue base) = .ok ⟨.int,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    refine ⟨⟨.var "self",.var env.base.state⟩,?_⟩
    rw [trBlock.eq_def]
    exact render_wrap env plain base [] d
  | step b agree init small _ ih =>
    simp only [List.length_cons] at room
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := location (b := b) loc
    obtain ⟨i,run⟩ := (init.resolve slot).translate env scope unit plain scalar (raiseLoc sub l) safe seen.seq.1 d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text .num) scope unit plain scalar
      (sub.trans inside) r safe seen.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [stmt,let_value scope unit agree,run,Bind.bind,Except.bind,tail]
    rfl

private theorem render_local {base body group b ls ps extra f proj}
    (steps : receiverNumbers f base ρ (b::ls) = some (ps,extra))
    (ok : Resolved s h ρ (receiverField base f proj) .num a)
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located p (localField base body group (b::ls) f proj))
    (safe : ∀ q, Inside p q → bvAt cx q = none)
    (seen : Seen id cx (copyMarks group ps proj)) (d : Nat) :
    ∃ t : Tm .empty Γ .int, tr (d+2*(b::ls).length+extra+6) .empty Γ cx
      (localField base body group (b::ls) f proj) = .ok ⟨.int,t⟩ := by
  have recv := loc.tight.projection.1
  obtain ⟨_,_,sub,_,inside⟩ := recv.suffix
  unfold copyMarks at seen
  obtain ⟨t,run⟩ := (prefix_ok steps).translate ok env scope unit plain scalar
    (loc.span.trans (recv.span.trans sub)) inside safe seen.tail.tail (d+2*(b::ls).length+extra+3) (by omega)
  have value : tr (d+2*(b::ls).length+extra+4) .empty Γ cx
      (.mk (.block (.mk (b::ls) (.mk .selfValue base) body)) group) = .ok ⟨.int,t⟩ := by
    rw [tr,plain.want]
    exact run
  exact ⟨_,Witness.Action.project_field (d+2*(b::ls).length+extra+4) proj (field := f)
    ⟨plain,receiver_slot ok scalar⟩ rfl (seen.1 _ (.tail _ (.head _))) value⟩

private theorem render_alias (rev : Bool) {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∧ rev = false ∨ op = .eq)
    (x : Ident) (lhs pat v pos : Span) (r : FieldLt)
    (u : Ident) (path q : Span) (same : u.text = x.text)
    (ok : Resolved s h ρ (receiverField r.base r.field r.proj) .num a)
    (env : DualTail.Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (seen : Seen id cx (aliasMarks v r u path sp)) (d : Nat) :
    ∃ t, renderAt Γ cx [(Sequential.Binding.mk x lhs pat (.mk .selfValue v) pos).stmt,
      .require (aliasInOrder rev op r u path) q] sp (d+13) = .ok t := by
  let next := cx.bind x.text
  let Δ := Γ.extend (cx.name x.text) .int
  have visible := env.push x.text .num
  obtain ⟨found,ty⟩ := visible.locals .num u.text (by simp [DualTail.push,same])
  have names : Names next [(path,u.text)] := seen.seq.2.seq.1.2
  have localRead (j : Nat) := Sequential.read ⟨u,path,r.base⟩ (j+2) (Γ := Δ) (cx := next) plain names found ty
  have projected (j : Nat) := Witness.Action.project_field (j+4) r.proj (field := r.field)
    (cx := next) (Γ := Δ) (e := .mk (.path ⟨[u],path⟩) r.base) (key := r.field.text) (ownerName := s.state) (id := id) ⟨plain,receiver_slot ok scalar⟩ rfl
    (seen.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (localRead j)
  have literal (j : Nat) := Witness.Action.literal (j+5) r.value (sp := r.rhs) (Γ := Δ) (cx := next) plain
    (seen.1 _ (.tail _ (.tail _ (.head _))))
  have bv {p : Span} (hit : next.tyAtRec next.unit p = some .int) : bvAt next p = none := by
    rw [bvAt,hit]; rfl
  have cond : ∃ z : Tm .empty Δ .bool,
      tr (d+9) .empty Δ next (aliasInOrder rev op r u path) = .ok ⟨.bool,z⟩ := by
    have nextPlain : NamedLt.Plain next.st := plain
    have l := bv (p := r.proj) (seen.1 _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have b := bv (p := r.rhs) (seen.1 _ (.tail _ (.tail _ (.head _))))
    rcases cmp with ⟨rfl,rfl⟩ | rfl
    · refine ⟨Tm.lt ⟨.var (next.name u.text),.var ty⟩ (Tm.intLit r.value),?_⟩
      simp only [aliasInOrder,aliasTest,Bool.false_eq_true,↓reduceIte]
      rw [tr,nextPlain.want]
      change trBinary (d+8) .empty Δ next .lt _ _ = _
      rw [trBinary]
      simp only [Expr.sp,l,b,Capture.at_int (d+6) (projected d),Capture.at_int (d+6) (literal d)]
      rfl
    · cases rev
      · refine ⟨Tm.eq ⟨.var (next.name u.text),.var ty⟩ (Tm.intLit r.value),?_⟩
        simp only [aliasInOrder,aliasTest,Bool.false_eq_true,↓reduceIte]
        rw [tr,nextPlain.want]
        change trBinary (d+8) .empty Δ next .eq _ _ = _
        rw [trBinary]
        simp only [Expr.sp,l,b,projected (d+1),Bind.bind,Except.bind,Capture.at_int (d+6) (literal d)]
        rfl
      · refine ⟨Tm.eq (Tm.intLit r.value) ⟨.var (next.name u.text),.var ty⟩,?_⟩
        simp only [aliasInOrder,↓reduceIte]
        rw [tr,nextPlain.want]
        change trBinary (d+8) .empty Δ next .eq _ _ = _
        rw [trBinary]
        simp only [Expr.sp,l,b,literal (d+1),Bind.bind,Except.bind,Capture.at_int (d+6) (projected d)]
        rfl
  obtain ⟨z,test⟩ := cond
  have init := env.base.base (ref := .receiver) rfl (by simp [FieldCopy.Base.paths])
    plain (by simp [Names,FieldCopy.Base.paths]) (d+8) v
  have last : ∃ t, renderAt Δ next [] sp (d+10) = .ok t :=
    ⟨_,(Fuel.self_run (Γ := Δ) (cx := next) (p := sp) .empty plain (visible.base.receiver rfl)
      visible.base.state).enough (by omega)⟩
  obtain ⟨t,rest⟩ := last
  refine render_receiver_bind x lhs pat pos (.inl rfl) init
    (t := (Alg.act .empty .int).req z t) ?_
  change renderAt Δ next _ _ _ = _
  unfold renderAt at rest ⊢
  rw [trBlockA.eq_def]
  simp only [BoolTail.atBool test,rest]
  rfl

private theorem render_bind (b : Sequential.Binding) {j d ann} (agree : Annotated.agrees j ann)
    (ordinary : BindRoot b.value) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    {x : Tm .empty Γ (target j)} {t}
    (init : tr d .empty Γ cx b.value = .ok ⟨target j,x⟩)
    (rest : renderAt (Γ.extend (cx.name b.binder.text) (target j)) (cx.bind b.binder.text)
      ss sp (d+1) = .ok t) :
    ∃ y, renderAt Γ cx (Annotated.stmt b ann :: ss) sp (d+3) = .ok y := by
  refine ⟨(Alg.act .empty .int).letAct (cx.name b.binder.text) x t,?_⟩
  have term := (Annotated.let_value scope unit agree d Γ b.value).trans init
  unfold renderAt at rest ⊢
  rcases b with ⟨name,l,p,v,q⟩
  dsimp only at ordinary term rest ⊢
  rcases ordinary with ordinary | ⟨_,_,_,rfl⟩
  case' inl => cases ordinary
  all_goals unfold Annotated.stmt <;> rw [trBlockA.eq_def] <;>
    simp only [trLet,calledAction,term,Bind.bind,Except.bind,rest] <;> rfl

/-- Γ and cx both extend after a let. Guard evaluation reads the same
final tables and continues under the unmodified action environment. -/
private theorem render_aux (plan : Steps (Resolved s h) sp ρ ss w k) (loc : Suffix p ss (.mk .selfValue sp))
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (safe : ∀ q, Inside p q → bvAt cx q = none)
    (seen : Seen id cx w) {fuel : Nat} (room : k ≤ fuel) :
    ∃ t, renderAt Γ cx ss sp fuel = .ok t := by
  induction plan generalizing p Γ cx fuel with
  | done =>
    exact ⟨_,(Fuel.self_run (p := sp) .empty plain (env.base.receiver rfl) env.base.state).enough room⟩
  | @requireStep _ c q _ a _ _ ok _ ih =>
    cases c
    obtain ⟨l,_,sub,_,r⟩ := SuffixAt.require loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2,by omega⟩
    obtain ⟨x,run⟩ := (guard_resolved ok).translate env scope unit plain scalar l safe seen.seq.1 d (by omega)
    obtain ⟨y,rest⟩ := ih r env scope unit plain scalar (fun q i => safe q (sub.trans i))
      seen.seq.2 (fuel := d+1) (by omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold renderAt at rest ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTail.atBool run,rest]
    rfl
  | @letStep b _ j _ a _ _ ann agree _ ordinary ok _ ih =>
    obtain ⟨l,_,sub,_,r⟩ := Annotated.location (b := b) loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3,by omega⟩
    obtain ⟨x,run⟩ := ok.translate env scope unit plain scalar l safe seen.seq.1 d (by omega)
    obtain ⟨y,rest⟩ := ih r (env.push b.binder.text j) scope unit plain scalar
      (fun q i => safe q (sub.trans i)) seen.seq.2 (fuel := d+1) (by omega)
    exact render_bind b agree (.inl ordinary) scope unit run rest
  | groupedStep x lhs pat base body group f proj pos _ slot _ ih
  | groupedIntStep x lhs pat base body group f proj pos _ _ slot _ ih =>
    obtain ⟨_,_,sub,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,scopedField base body group f proj,pos⟩) loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+6+3 := ⟨fuel-9,by omega⟩
    obtain ⟨t,init⟩ := render_group (gs := []) (body := body) slot env plain scalar seen.seq.1 d
    obtain ⟨y,rest⟩ := ih r (env.push x.text .num) scope unit plain scalar
      (fun q i => safe q (sub.trans i)) seen.seq.2 (fuel := d+6+1) (by omega)
    refine render_bind ⟨x,lhs,pat,scopedField base body group f proj,pos⟩ (j := .num)
      ?_ (.inr ⟨_,_,_,rfl⟩) scope unit init rest
    first | assumption | rfl
  | wrapStep x lhs pat base body group gs f proj pos _ agree _ slot _ ih =>
    obtain ⟨_,_,sub,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩) loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2*gs.length+6+3 := ⟨fuel-(2*gs.length+9),by omega⟩
    obtain ⟨t,init⟩ := render_group (gs := gs) (body := body) slot env plain scalar seen.seq.1 d
    obtain ⟨y,rest⟩ := ih r (env.push x.text .num) scope unit plain scalar
      (fun q i => safe q (sub.trans i)) seen.seq.2 (fuel := d+2*gs.length+6+1) (by omega)
    refine render_bind ⟨x,lhs,pat,wrappedField base body group gs f proj,pos⟩ (j := .num)
      agree (.inr ⟨_,_,_,rfl⟩) scope unit init rest
  | @localStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ steps agree _ slot _ ih =>
    obtain ⟨l,_,sub,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2*(b::ls).length+6+3 := ⟨fuel-(2*(b::ls).length+9),by omega⟩
    obtain ⟨t,init⟩ := render_local (body := body) (field_keep f (group_keep (copy_keep steps))) slot env scope unit plain scalar l safe seen.seq.1 d
    obtain ⟨y,rest⟩ := ih r (env.push x.text .num) scope unit plain scalar
      (fun q i => safe q (sub.trans i)) seen.seq.2 (fuel := d+2*(b::ls).length+6+1) (by omega)
    refine render_bind ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ (j := .num)
      agree (.inr ⟨_,_,_,rfl⟩) scope unit init rest
  | @copyStep x lhs pat base body group b ls ps f proj pos _ _ _ _ _ _ steps agree _ slot _ ih =>
    obtain ⟨l,_,sub,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2*(b::ls).length+6+3 := ⟨fuel-(2*(b::ls).length+9),by omega⟩
    obtain ⟨t,init⟩ := render_local (body := body) (field_keep f (group_keep steps)) slot env scope unit plain scalar l safe seen.seq.1 d
    obtain ⟨y,rest⟩ := ih r (env.push x.text .num) scope unit plain scalar
      (fun q i => safe q (sub.trans i)) seen.seq.2 (fuel := d+2*(b::ls).length+6+1) (by omega)
    refine render_bind ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ (j := .num)
      agree (.inr ⟨_,_,_,rfl⟩) scope unit init rest
  | @groupStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ steps agree _ slot _ ih
  | @fieldStep x lhs pat base body group b ls ps extra f proj pos γ _ _ _ _ _ steps agree _ slot _ ih =>
    have actual : receiverNumbers f base γ (b::ls) = some (ps,extra) := by first | exact field_keep f steps | exact steps
    obtain ⟨l,_,sub,_,r⟩ := Annotated.location
      (b := ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩) loc
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2*(b::ls).length+extra+6+3 := ⟨fuel-(2*(b::ls).length+extra+9),by omega⟩
    obtain ⟨t,init⟩ := render_local (body := body) actual slot env scope unit plain scalar l safe seen.seq.1 d
    obtain ⟨y,rest⟩ := ih r (env.push x.text .num) scope unit plain scalar
      (fun q i => safe q (sub.trans i)) seen.seq.2 (fuel := d+2*(b::ls).length+extra+6+1) (by omega)
    refine render_bind ⟨x,lhs,pat,localField base body group (b::ls) f proj,pos⟩ (j := .num)
      agree (.inr ⟨_,_,_,rfl⟩) scope unit init rest
  | stateStep x lhs pat v pos r u path q _ same slot =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+13 := ⟨fuel-13,by omega⟩
    exact render_alias false (.inl ⟨rfl,rfl⟩) x lhs pat v pos r u path q same slot env plain scalar seen d
  | stateEqStep x lhs pat v pos r u path q _ same slot =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+13 := ⟨fuel-13,by omega⟩
    exact render_alias false (.inr rfl) x lhs pat v pos r u path q same slot env plain scalar seen d
  | stateRevStep x lhs pat v pos r u path q _ same slot =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+13 := ⟨fuel-13,by omega⟩
    exact render_alias true (.inr rfl) x lhs pat v pos r u path q same slot env plain scalar seen d

private theorem renderResolved (plan : Steps (Resolved s h) sp empty ss w k) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (scope : PlainScope st) (plain : NamedLt.Plain st)
    (scalar : Scalar s id st) (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h st) q = none)
    (seen : Seen id (NamedLt.bound h st) w) {fuel} (room : k ≤ fuel) :
    ∃ t, atFuel h st ss sp fuel = .ok t := by
  have visible := Scope.origin (view h) st
  rw [CompareGuards.context has] at visible
  have env : DualTail.Env h empty (Model.selfTy .int) (NamedLt.bound h st) :=
    ⟨visible,by simp [empty]⟩
  have state : (NamedLt.bound h st).st = st := (Witness.Action.context_frame true h st).1
  have unit := (Witness.Action.context_frame true h st).2
  exact render_aux plan loc env (state.symm ▸ scope) unit (by rw [state]; exact plain)
    (by rw [state]; exact scalar) safe seen room

theorem Plan.render (plan : Plan sp empty ss w k) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (scope : PlainScope st) (plain : NamedLt.Plain st)
    (scalar : Scalar s id st) (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h st) q = none)
    (seen : Seen id (NamedLt.bound h st) w) {fuel} (room : k ≤ fuel) :
    ∃ t, atFuel h st ss sp fuel = .ok t :=
  renderResolved (Steps.map plan fun ok => .prior ok) loc has scope plain scalar safe seen room

open LocalGuards (Recorded)

/-- The coverage premise is the source walk at the empty action scope.
All checker inputs, writes, and sufficient fuel follow from that walk
and independent validity. -/
theorem complete {stmt b}
    (hit : analyze sp empty (stmt :: ss) = some (w,b))
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (act : h.2.kind = .action)
    (shape : h.2.body = .mk (stmt :: ss) (.mk .selfValue sp) outer)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h) :
    b ≤ 768 ∧ ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      Recorded src.layout h w last ∧
      (∀ k, b ≤ k → ∃ u, atFuel h last (stmt :: ss) sp k = .ok u) ∧
      stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true =
        atFuel h last (stmt :: ss) sp 1000 := by
  have plan : Proposed sp empty (stmt :: ss) w b := analyze_sound hit
  have placed := (header_ranges v.2.1 hf).1 h mem
  obtain ⟨has,room,resolved⟩ := derive plan placed ((signature_inputs v hf).typed h mem)
    (body_inputs v hf h mem) (Sequential.budgets v hf h mem) shape
  refine ⟨room,ReceiverConjunction.finish_action v hf mem act shape others has
    (outside act shape) (by omega) ?_⟩
  intro p loc
  exact ⟨ranges plan loc,fun ready plain => checkResolved resolved loc has room ready plain,
    fun scope plain scalar safe seen fuel => renderResolved resolved loc has scope plain scalar safe seen fuel⟩


/-! A sufficient source grammar for receiver projections in action sequences.
The indices count the longest charged path, including statement suffixes.
No production consults a picker, a checker table or a translation result. -/
open Annotated.ArithmeticCoverage (Annotation)
open DualTail (Kind)

inductive ScalarTerm (label : String) (ρ : Context) : SExpr → Nat → Prop where
  | int {i sp} : ScalarTerm label ρ (.mk (.int i) sp) 1
  | path {x : Ident} {p sp} (localName : x.text ∈ ρ .num) :
      ScalarTerm label ρ (.mk (.path ⟨[x],p⟩) sp) 1
  | field {f : Ident} {base sp} (same : f.text = label) :
      ScalarTerm label ρ (receiverField base f sp) 2
  | pair {l r u v sp} {op : _root_.Surface.BinaryOp} (kind : op = .add ∨ op = .sub)
      (left : ScalarTerm label ρ l u) (right : ScalarTerm label ρ r v) :
      ScalarTerm label ρ (.mk (.binary op l r) sp) (max u v + 1)

/-- The field spelling belongs to the receiver of the enclosing projection.
Its declaration is checked independently by Valid. -/
inductive FieldTest (label : String) : SExpr → Nat → Prop where
  | direct (r : FieldLt) {op : _root_.Surface.BinaryOp} (rev : Bool)
      (same : r.field.text = label) (kind : op = .lt ∨ op = .eq) :
      FieldTest label (comparisonTerm op rev r) 3
  | neg (r : FieldLt) {op : _root_.Surface.BinaryOp} (rev : Bool) (sp : Span)
      (same : r.field.text = label) (kind : op = .lt ∨ op = .eq) :
      FieldTest label (.mk (.unary .not (comparisonTerm op rev r)) sp) 4

inductive FieldValue (label : String) (ρ : Context) : SExpr → Kind → Nat → Prop where
  | number {e n} (term : ScalarTerm label ρ e n) : FieldValue label ρ e .num n
  | test {e n} (term : FieldTest label e n) : FieldValue label ρ e .flag n

/-- Initializers see the incoming context. The suffix alone sees the new name. -/
inductive FieldLine (label : String) : Context → List SStmt → SExpr → Nat → Prop where
  | done {ρ e n} (tail : ScalarTerm label ρ e n) : FieldLine label ρ [] e n
  | bind (b : Sequential.Binding) {ρ j ann ss e n m}
      (safe : b.binder.text ≠ "self") (note : Annotation j ann)
      (init : FieldValue label ρ b.value j n)
      (rest : FieldLine label (push ρ b.binder.text j) ss e m) :
      FieldLine label ρ (Annotated.stmt b ann :: ss) e (max n m + 1)

variable {f : Ident} {n : Nat} {j : Kind}

private theorem ScalarTerm.recognized {d} (t : ScalarTerm f.text ρ e n) (room : n ≤ d) :
    sameFields f.text d e ∧ ∃ a, numbers (ρ .num) d e = some a ∧ a.height = n := by
  induction t generalizing d with
  | int => cases d with
    | zero => omega
    | succ => exact ⟨rfl,_,rfl,rfl⟩
  | path mem =>
    cases d with
    | zero => omega
    | succ => simp [sameFields,numbers,mem,Series.atom]
  | field same =>
    cases d with
    | zero => omega
    | succ => simp [receiverField,sameFields,same,numbers]
  | pair kind _ _ left right =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨lab,u,run,hu⟩ := left (d := d) (by omega)
      obtain ⟨tag,v,hit,hv⟩ := right (d := d) (by omega)
      refine ⟨by simp [sameFields,lab,tag],?_⟩
      rcases kind with rfl | rfl <;> simp [numbers,run,hit,joinNumbers,hu,hv] <;> split <;> rfl

private abbrev sibling (select : Series.Parse → Annotated.Picker) (f : Ident) :=
  select (enclosed (selectWalk select) true f 15)

private theorem FieldTest.miss (t : FieldTest f.text e n) (ρ : Context) :
    Annotated.typedPick 15 ρ e = none ∧
      ∀ walk, mixedValue (enclosed walk true f 15) ρ e = none := by
  cases t with
  | direct r rev same kind =>
    rcases kind with rfl | rfl <;> cases rev <;> refine ⟨rfl,fun walk => ?_⟩ <;>
      simp only [comparisonTerm, mixedValue, enclosed, sameFields, same, beq_self_eq_true,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte,numbers] <;> rfl
  | neg r rev _ _ kind =>
    rcases kind with rfl | rfl <;> cases rev <;> exact ⟨rfl,fun _ => rfl⟩

/-- When a prior selection exists, the two choices agree on every entry. -/
private def Follows (old new : Option (Kind × Series.Info)) (j : Kind) (n : Nat) :=
  ∃ a, new = some (j,a) ∧ a.height = n ∧ (old = none ∨ old = some (j,a))

private theorem FieldTest.chosen (t : FieldTest f.text e n) (ρ : Context) :
    Follows (sibling (testedValue f) f ρ e) (sibling (negatedValue f) f ρ e) .flag n := by
  have miss := (t.miss ρ).2
  simp only [sibling,negatedValue,testedValue,extendPick,miss]
  cases t with
  | direct r rev same kind =>
    rcases kind with rfl | rfl <;> cases rev <;>
      simp [Follows,guard,comparisonTerm,fieldTest,comparisonOp,sameFields,same,numbers,
        Series.test,Series.atom]
  | neg r rev sp same kind =>
    rcases kind with rfl | rfl <;> cases rev <;>
      simp [Follows,guard,comparisonTerm,fieldTest,comparisonOp,sameFields,same,numbers,
        notInfo,Series.test,Series.atom]

private theorem ScalarTerm.chosen (t : ScalarTerm f.text ρ e n) (room : n ≤ 15) :
    Follows (sibling (testedValue f) f ρ e) (sibling (negatedValue f) f ρ e) .num n := by
  have lab := (t.recognized (d := 16) (by omega)).1
  obtain ⟨_,a,hit,height⟩ := t.recognized room
  have select (walk) : enclosed walk true f 15 ρ e = some a := by
    rw [enclosed]
    dsimp only
    rw [ite_eq_left lab]
    exact hit
  refine ⟨a,?_,height,.inr ?_⟩ <;>
    simp only [sibling,negatedValue,testedValue,extendPick,mixedValue,select]

private theorem FieldValue.chosen (v : FieldValue f.text ρ e j n) (room : n ≤ 15) :
    Follows (sibling (testedValue f) f ρ e) (sibling (negatedValue f) f ρ e) j n := by
  cases v with
  | number t => exact t.chosen room
  | test t => exact t.chosen ρ

private theorem note_ok {ann} (note : Annotation j ann) : Annotated.agrees j ann := by
  cases note <;> simp [Annotated.agrees]

private theorem FieldLine.chosen (line : FieldLine f.text ρ ss e n) (room : n ≤ 15) :
    ss.all keepsSelf ∧
    Follows (Annotated.scan (sibling (testedValue f) f) ρ ss e)
      (Annotated.scan (sibling (negatedValue f) f) ρ ss e) .num n := by
  induction line with
  | done t => exact ⟨rfl,t.chosen room⟩
  | @bind b ctx k ann rest tail h m safe note init _ ih =>
    obtain ⟨all,v,next,hv,older⟩ := ih (by omega)
    obtain ⟨u,first,hu,prior⟩ := init.chosen (f := f) (by omega)
    have agree := note_ok note
    refine ⟨by simp [Annotated.stmt,keepsSelf,safe,all],Series.cons u v,?_,?_,?_⟩
    · simp only [Annotated.stmt,Annotated.scan,first,Option.bind_eq_bind,Option.bind_some,
        agree,↓reduceIte,next]
      rfl
    · simp [Series.cons,hu,hv]
    · rcases prior with bad | old
      · left
        simp only [Annotated.stmt,Annotated.scan,bad,Option.bind_eq_bind,Option.bind_none]
      · simp only [Annotated.stmt,Annotated.scan,old,Option.bind_eq_bind,Option.bind_some,
          agree,↓reduceIte]
        rcases older with bad | good
        · left; rw [bad]; rfl
        · right; rw [good]; rfl

/-- A comparison first makes the receiver dependency explicit. The rest
can freely alternate comparisons, copies and arithmetic in lexical order.
The block itself takes the sixteenth level of the prefix allowance. -/
inductive FieldBlock (label : String) (ρ : Context) : SExpr → Nat → Prop where
  | mk (b : Sequential.Binding) {ann ss tail u v} (body sp : Span)
      (safe : b.binder.text ≠ "self") (note : Annotation .flag ann)
      (first : FieldTest label b.value u)
      (rest : FieldLine label (push ρ b.binder.text .flag) ss tail v)
      (room : max u v + 1 ≤ 15) :
      FieldBlock label ρ (.mk (.block (.mk (Annotated.stmt b ann :: ss) tail body)) sp)
        (max u v + 2)

private theorem enclosed_block {select : Series.Parse → Annotated.Picker}
    {b : SStmt} {body p} (safe : (b::ss).all keepsSelf) :
    enclosed (selectWalk select) true f 16 ρ (.mk (.block (.mk (b::ss) e body)) p) =
      (match Annotated.scan (sibling select f) ρ (b::ss) e with
       | some (.num,a) => some (Series.enclose p a)
       | _ => none) := by
  rw [enclosed]
  simp only [sameFields,Bool.false_eq_true,↓reduceIte,Bool.true_and,safe]
  unfold selectWalk
  change (match Annotated.scan (sibling select f) ρ (b::ss) e with
          | some (.num,a) => some a | _ => none).map _ = _
  cases Annotated.scan (sibling select f) ρ (b::ss) e with
  | none => rfl
  | some pair => rcases pair with ⟨_|_,_⟩ <;> rfl

private theorem FieldBlock.chosen (block : FieldBlock f.text ρ e n) :
    prefixPick (some f) ρ e = none ∧ n ≤ 16 ∧
      ∃ a, checkedPrefixPick .negated true (some f) ρ e = some (.num,a) ∧ a.height = n := by
  cases block with
  | @mk b ann ss tail u v body root safe note first rest room =>
    have line := FieldLine.bind b safe note (.test first) rest
    obtain ⟨all,a,chosen,size,old⟩ := line.chosen (f := f) room
    have noLocal := (first.miss ρ).1
    have noMix : sibling mixedValue f ρ b.value = none := (first.miss ρ).2 _
    let expr : SExpr := .mk (.block (.mk (Annotated.stmt b ann :: ss) tail body)) root
    have prior : prefixPick (some f) ρ expr = none := by
      unfold expr
      rw [prefixPick,Annotated.typedPick]
      simp only [Annotated.stmt,Annotated.scan,
        noLocal,Option.bind_eq_bind,Option.bind_none,sameFields,Bool.false_eq_true,↓reduceIte]
    refine ⟨prior,by omega,Series.enclose root a,?_,by simp [Series.enclose,size,Nat.add_assoc]⟩
    have miss : Annotated.scan (sibling mixedValue f) ρ (Annotated.stmt b ann :: ss) tail = none := by
      simp only [Annotated.stmt,Annotated.scan,noMix,Option.bind_eq_bind,Option.bind_none]
    unfold expr at prior
    rcases old with prev | prev <;>
      simp only [checkedPrefixPick,extendPick,testedPick,scopedPick,prior,ArithmeticRoots.walk,
        ArithmeticRoots.bind,enclosed_block all,miss,chosen,prev,Option.map_none,Option.map_some]

private theorem FieldBlock.prefix {b : Sequential.Binding} {ann}
    (block : FieldBlock f.text ρ b.value n) (safe : b.binder.text ≠ "self")
    (note : Annotation .num ann) (base : Span) :
    ∃ ps, receiverNumbers f base ρ [Annotated.stmt b ann] = some (ps,3*(n-1)) := by
  obtain ⟨prior,bound,a,chosen,height⟩ := block.chosen
  have eligible : eligiblePrefix .negated (some f) ρ b.value true := by simp [eligiblePrefix,prior]
  unfold receiverNumbers
  simp [Annotated.stmt,scanGroups,note_ok note,safe,chosen,height,bound,eligible]

/-- Action bodies assembled from integer bindings, local arithmetic guards
and projections with a mixed numeric initializer. Only the new integer
binding escapes the projection. -/
inductive FieldSequence : Context → List SStmt → Prop where
  | done {ρ : _} : FieldSequence ρ []
  | seed {ρ ss : _} (x : Ident) (lhs pat : Span) (i : Int) (lit pos : Span) {ann}
      (safe : x.text ≠ "self") (note : Annotation .num ann)
      (rest : FieldSequence (push ρ x.text .num) ss) :
      FieldSequence ρ (Annotated.stmt ⟨x,lhs,pat,.mk (.int i) lit,pos⟩ ann :: ss)
  | requireStep {ρ ss l r : _} {op : _root_.Surface.BinaryOp} (root pos : Span)
      (kind : op = .lt ∨ op = .eq)
      (left : Annotated.ArithmeticCoverage.Tree Annotated.ArithmeticCoverage.Atom ρ 15 l)
      (right : Annotated.ArithmeticCoverage.Tree Annotated.ArithmeticCoverage.Atom ρ 15 r)
      (rest : FieldSequence ρ ss) :
      FieldSequence ρ (.require (.mk (.binary op l r) root) pos :: ss)
  | project {ρ ss n ann inner : _} (x : Ident) (lhs pat base body group : Span)
      (f : Ident) (proj pos : Span) (b : Sequential.Binding)
      (safe : x.text ≠ "self") (note : Annotation .num ann)
      (validName : b.binder.text ≠ "self") (localType : Annotation .num inner)
      (init : FieldBlock f.text ρ b.value n)
      (rest : FieldSequence (push ρ x.text .num) ss) :
      FieldSequence ρ (Annotated.stmt ⟨x,lhs,pat,
        localField base body group [Annotated.stmt b inner] f proj,pos⟩ ann :: ss)

private theorem FieldSequence.steps (seq : FieldSequence ρ ss) (sp : Span) :
    ∃ w k, Proposed sp ρ ss w k := by
  induction seq with
  | done => exact ⟨_,_,.done⟩
  | seed x lhs pat i lit pos safe note _ ih =>
    obtain ⟨w,k,tail⟩ := ih
    exact ⟨_,_,.letStep ⟨x,lhs,pat,.mk (.int i) lit,pos⟩ (note_ok note) safe .number rfl tail⟩
  | requireStep root pos kind left right _ ih =>
    obtain ⟨w,k,tail⟩ := ih
    obtain ⟨a,ok⟩ := left.operators (d := 15) root kind right (Annotated.ArithmeticCoverage.typed_atoms 15)
    refine ⟨_,_,.requireStep (a := a) (.inl ?_) tail⟩
    rw [Annotated.typedPick]
    dsimp only
    rw [ok]
  | project x lhs pat base body group f proj pos b safe note validName localType init _ ih =>
    obtain ⟨w,k,tail⟩ := ih
    obtain ⟨ps,run⟩ := init.prefix validName localType base
    exact ⟨_,_,.fieldStep x lhs pat base body group f proj pos run (note_ok note) safe rfl tail⟩

/-- Source-only coverage. Both the writes and the cost are outputs. -/
theorem FieldSequence.recognized (seq : FieldSequence ρ ss) (sp : Span) :
    ∃ w b, analyze sp ρ ss = some (w,b) := by
  obtain ⟨w,b,plan⟩ := seq.steps sp
  exact ⟨w,b,plan.analyzed⟩

/-- Eliminate the scanner premise from action completeness for the grammar.
Validity still supplies the schema, range, body and request obligations. -/
theorem FieldSequence.complete {stmt} (seq : FieldSequence empty (stmt :: ss))
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (act : h.2.kind = .action)
    (shape : h.2.body = .mk (stmt :: ss) (.mk .selfValue sp) outer)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h) :
    ∃ w b, analyze sp empty (stmt :: ss) = some (w,b) ∧ b ≤ 768 ∧
      ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      Recorded src.layout h w last ∧
      (∀ k, b ≤ k → ∃ u, atFuel h last (stmt :: ss) sp k = .ok u) ∧
      stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true =
        atFuel h last (stmt :: ss) sp 1000 := by
  obtain ⟨w,b,hit⟩ := seq.recognized sp
  exact ⟨w,b,hit,ActionScope.complete hit v hf mem act shape others⟩

end Pipeline.Surface.Tr.Fragment.ActionScope

namespace Pipeline.Surface.Tr.Fragment.Witness.ActionLocals
open _root_.Surface LocalTail
open ActionScope (analyze)
open Compare (graphWith fileWith stepWith)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

def localName (shadow : Bool) := if shadow then "x" else "y"

def binding (name : String) (lo : Nat) (e : SExpr) : SStmt :=
  let p := Span.mk lo (lo+1)
  Sequential.Binding.stmt ⟨ident name lo,p,p,e,⟨lo,e.sp.hi⟩⟩

def test (name : String) (lo : Nat) (rev : Bool) : SExpr :=
  let lit := fun i => Expr.mk (.int 2) ⟨i,i+1⟩
  let pair := if rev then (lit lo,ref name (lo+4)) else (ref name lo,lit (lo+4))
  .mk (.binary .lt pair.1 pair.2) ⟨lo,lo+5⟩

/-- The second initializer reads the initial integer after a guard.
Its Boolean result is shadowed by an integer in the next guard's block,
then read again after that block pops. -/
def guards (shadow : Bool) (initial := "x") (last : Option String := none) : List SStmt :=
  let x := localName shadow
  let inner := binding x 151 (.mk (.int 1) ⟨155,156⟩)
  let nested := Expr.mk (.block (.mk [inner] (test x 158 false) ⟨150,165⟩)) ⟨150,165⟩
  [binding "x" 114 (.mk (.int 1) ⟨118,119⟩),
   .require (test "x" 122 false) ⟨120,128⟩,
   binding x 131 (test initial 135 shadow),
   .require nested ⟨148,166⟩,
   .require (ref (last.getD x) 171) ⟨167,173⟩]

def graph (shadow : Bool) := graphWith (guards shadow)

def marks (shadow : Bool) : Writes :=
  let x := localName shadow
  let pair : TypeWrites := if shadow then [(⟨139,140⟩,.number),(⟨135,136⟩,.number)]
    else [(⟨135,136⟩,.number),(⟨139,140⟩,.number)]
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag)] ++ pair ++
    [(⟨135,140⟩,.flag),(⟨155,156⟩,.number),(⟨158,159⟩,.number),(⟨162,163⟩,.number),
     (⟨158,163⟩,.flag),(⟨150,165⟩,.flag),(⟨171,172⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨171,172⟩,x),(⟨158,159⟩,x),
    (if shadow then ⟨139,140⟩ else ⟨135,136⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem schedule (shadow : Bool) :
    analyze ⟨180,184⟩ DualTail.empty (guards shadow) = some (marks shadow,19) := by
  cases shadow <;> rfl

theorem valid (shadow : Bool) :
    ∃ src, Valid (graph shadow) "demo" src ∧ src.size = ⟨69,9⟩ := by
  suffices h : (bounded (graph shadow) "demo").map Source.size = some ⟨69,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> decide +kernel

theorem outside (shadow : Bool) {w k} :
    ¬ Fragment.ReceiverConjunction.Sequence ⟨180,184⟩ (guards shadow) w k := by
  intro plan
  cases plan

/-- y does not exist before its own declaration. The old x remains
numeric in the distinct-name case, and cannot serve as the flag. -/
theorem rejected :
    ∀ ss ∈ [guards false "y", guards false "x" (some "x"), guards true "x" (some "y")],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone ∧
      (analyze ⟨180,184⟩ DualTail.empty ss).isNone := by
  simp only [List.forall_mem_cons]
  decide +kernel

theorem complete (shadow : Bool) :
    ∃ src st t, Valid (graph shadow) "demo" src ∧ Front.run (graph shadow) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph shadow) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧
      Recorded src.layout (stepWith (guards shadow)) (marks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith (guards shadow)) st (guards shadow) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith (guards shadow)) st (guards shadow) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := valid shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (guards shadow)) (file := fileWith (guards shadow))
      (outer := ⟨112,233⟩) (schedule shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (guards shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

end Pipeline.Surface.Tr.Fragment.Witness.ActionLocals

namespace Pipeline.Surface.Tr.Fragment.Witness.ActionTypes
open _root_.Surface LocalTail
open ActionLocals (marks localName guards)
open Compare (graphWith fileWith stepWith)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

/-- Annotate the first let, preserving all original spans. With an
explicit second annotation move that binder one byte earlier to make
room for Bool. Initializer and use sites do not move. -/
def statements (shadow : Bool) (second : Option String) (initial := "x") : List SStmt :=
  match guards shadow initial with
  | .let_ p _ v s :: cond :: next :: rest =>
    let later := match second, next with
      | some name, .let_ _ _ value pos =>
        let lhs := ident (localName shadow) 130
        Annotated.stmt ⟨lhs,lhs.span,lhs.span,value,⟨130,pos.hi⟩⟩ (some (ty name 131))
      | _, _ => next
    .let_ p (some (ty "Int" 115)) v s :: cond :: later :: rest
  | _ => []

def body (shadow both : Bool) := statements shadow (if both then some "Bool" else none)

theorem schedule (shadow both : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (body shadow both) = some (marks shadow,19) := by
  cases shadow <;> cases both <;> rfl

theorem valid (shadow both : Bool) :
    ∃ src, Valid (graphWith (body shadow both)) "demo" src ∧
      src.size = ⟨if both then 71 else 70,9⟩ := by
  suffices h : (bounded (graphWith (body shadow both)) "demo").map Source.size =
      some ⟨if both then 71 else 70,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases both <;> decide +kernel

/-- The comparison returns Bool in either order. An annotation cannot
change its sort or make its result visible to its own initializer. -/
theorem rejected (shadow : Bool) :
    ∀ ss ∈ [statements shadow (some "Int"), statements shadow (some "Bool") "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone ∧
      (ActionScope.analyze ⟨180,184⟩ DualTail.empty ss).isNone := by
  simp only [List.forall_mem_cons]
  cases shadow <;> decide +kernel

theorem complete (shadow both : Bool) :
    let ss := body shadow both
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (marks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := valid shadow both
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (body shadow both)) (file := fileWith (body shadow both))
      (outer := ⟨112,233⟩) (schedule shadow both) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (body shadow both))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

end Pipeline.Surface.Tr.Fragment.Witness.ActionTypes

namespace Pipeline.Surface.Tr.Fragment.Witness.ActionField
open _root_.Surface LocalTail
open Compare (graphWith fileWith stepWith)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

/-- A receiver comparison after an earlier guard. The result either
shadows the first integer or binds a distinct name. -/
def comparisonBody (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (fieldName := "n") (annotation := "Bool") : List SStmt :=
  match ActionTypes.statements shadow (some annotation) with
  | a :: c :: .let_ p ann _ _ :: rest =>
    let pair := if rev then
        (Expr.mk (.int 2) ⟨135,136⟩,ReceiverGuard.projection fieldName 139)
      else (ReceiverGuard.projection fieldName 135,Expr.mk (.int 2) ⟨144,145⟩)
    let e := Expr.mk (.binary op pair.1 pair.2) ⟨135,145⟩
    a :: c :: .let_ p ann e ⟨130,145⟩ :: rest
  | _ => []

def orderedBody (rev shadow : Bool) (fieldName := "n") (annotation := "Bool") : List SStmt :=
  comparisonBody .lt rev shadow fieldName annotation

def body (shadow : Bool) (fieldName := "n") (annotation := "Bool") : List SStmt :=
  orderedBody false shadow fieldName annotation

private def actionMarks (shadow : Bool) (visits : TypeWrites) (reads : LocalWrites)
    (root : Span := ⟨135,145⟩) : Writes :=
  let x := ActionLocals.localName shadow
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag)] ++ visits ++
    [(root,.flag),(⟨155,156⟩,.number),(⟨158,159⟩,.number),(⟨162,163⟩,.number),
     (⟨158,163⟩,.flag),(⟨150,165⟩,.flag),(⟨171,172⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨171,172⟩,x),(⟨158,159⟩,x)] ++ reads ++ [(⟨122,123⟩,"x")]⟩

def orderedMarks (rev shadow : Bool) : Writes :=
  let visits : TypeWrites := if rev then
      [(⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨135,136⟩,.number)]
    else [(⟨135,139⟩,.state),(⟨135,141⟩,.number),(⟨144,145⟩,.number)]
  actionMarks shadow visits []

def marks (shadow : Bool) := orderedMarks false shadow

theorem comparison_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (comparisonBody op rev shadow) =
      some (orderedMarks rev shadow,19) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem ordered_schedule (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (orderedBody rev shadow) =
      some (orderedMarks rev shadow,19) :=
  comparison_schedule (.inl rfl) rev shadow

theorem schedule (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (body shadow) = some (marks shadow,19) :=
  ordered_schedule false shadow

theorem gain (shadow : Bool) :
    ActionScope.analyzeWith (Annotated.typedPick 16) ⟨180,184⟩ DualTail.empty (body shadow) =
      none := by
  cases shadow <;> rfl

theorem reverse_gain (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.forward ⟨180,184⟩ DualTail.empty
      (orderedBody true shadow) = none := by
  cases shadow <;> rfl

theorem equality_gain (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.less ⟨180,184⟩ DualTail.empty
      (comparisonBody .eq rev shadow) = none := by
  cases rev <;> cases shadow <;> rfl

theorem comparison_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (comparisonBody op rev shadow)) "demo" src ∧ src.size = ⟨72,9⟩ := by
  suffices h : (bounded (graphWith (comparisonBody op rev shadow)) "demo").map Source.size = some ⟨72,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem ordered_valid (rev shadow : Bool) :
    ∃ src, Valid (graphWith (orderedBody rev shadow)) "demo" src ∧ src.size = ⟨72,9⟩ :=
  comparison_valid (.inl rfl) rev shadow

theorem valid (shadow : Bool) :
    ∃ src, Valid (graphWith (body shadow)) "demo" src ∧ src.size = ⟨72,9⟩ :=
  ordered_valid false shadow

/-- The local x does not introduce a field x. The syntax scan cannot
detect a missing field, but it does reject a wrong result annotation. -/
theorem comparison_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (comparisonBody op rev shadow "x") =
      some (orderedMarks rev shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (comparisonBody op rev shadow "n" "Int") = none ∧
    ∀ ss ∈ [comparisonBody op rev shadow "x",comparisonBody op rev shadow "n" "Int"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,by decide +kernel⟩

theorem ordered_rejected (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (orderedBody rev shadow "x") =
      some (orderedMarks rev shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (orderedBody rev shadow "n" "Int") = none ∧
    ∀ ss ∈ [orderedBody rev shadow "x",orderedBody rev shadow "n" "Int"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone :=
  comparison_rejected (.inl rfl) rev shadow

theorem rejected (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (body shadow "x") = some (marks shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (body shadow "n" "Int") = none ∧
    ∀ ss ∈ [body shadow "x",body shadow "n" "Int"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone :=
  ordered_rejected false shadow

theorem comparison_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := comparisonBody op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (orderedMarks rev shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := comparison_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (comparisonBody op rev shadow))
      (file := fileWith (comparisonBody op rev shadow))
      (outer := ⟨112,233⟩) (comparison_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (comparisonBody op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

theorem ordered_complete (rev shadow : Bool) :
    let ss := orderedBody rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (orderedMarks rev shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 :=
  comparison_complete (.inl rfl) rev shadow

theorem complete (shadow : Bool) :
    let ss := body shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (marks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 :=
  ordered_complete false shadow

/-- Read the incoming x, including when the result itself binds x.
An integer nested in the next guard must not replace the Boolean result. -/
def pathComparison (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (fieldName := "n") (annotation := "Bool")
    (name := "x") : List SStmt :=
  match ActionTypes.statements shadow (some annotation) with
  | a :: c :: .let_ p ann _ _ :: rest =>
    let pair := if rev then (ref name 135,ReceiverGuard.projection fieldName 139)
      else (ReceiverGuard.projection fieldName 135,ref name 144)
    let e := Expr.mk (.binary op pair.1 pair.2) ⟨135,145⟩
    a :: c :: .let_ p ann e ⟨130,145⟩ :: rest
  | _ => []

def pathBody (rev shadow : Bool) (fieldName := "n") (annotation := "Bool")
    (name := "x") : List SStmt :=
  pathComparison .eq rev shadow fieldName annotation name

def pathMarks (rev shadow : Bool) : Writes :=
  let visits : TypeWrites := if rev then
      [(⟨135,136⟩,.number),(⟨139,143⟩,.state),(⟨139,145⟩,.number)]
    else [(⟨135,139⟩,.state),(⟨135,141⟩,.number),(⟨144,145⟩,.number)]
  let pos : Span := if rev then ⟨135,136⟩ else ⟨144,145⟩
  actionMarks shadow visits [(pos,"x")]

theorem pair_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathComparison op rev shadow) =
      some (pathMarks rev shadow,19) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem path_schedule (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathBody rev shadow) =
      some (pathMarks rev shadow,19) :=
  pair_schedule (.inr rfl) rev shadow

theorem path_gain (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.literalPick ⟨180,184⟩ DualTail.empty
      (pathBody rev shadow) = none := by
  cases rev <;> cases shadow <;> rfl

theorem less_gain (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.equalityPick ⟨180,184⟩ DualTail.empty
      (pathComparison .lt rev shadow) = none := by
  cases rev <;> cases shadow <;> rfl

theorem pair_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (pathComparison op rev shadow)) "demo" src ∧ src.size = ⟨72,9⟩ := by
  suffices h : (bounded (graphWith (pathComparison op rev shadow)) "demo").map Source.size = some ⟨72,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem path_valid (rev shadow : Bool) :
    ∃ src, Valid (graphWith (pathBody rev shadow)) "demo" src ∧ src.size = ⟨72,9⟩ :=
  pair_valid (.inr rfl) rev shadow

/-- The field cannot resolve to the local x. The initializer also cannot
use an unbound y, even when that is the name being introduced. -/
theorem pair_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathComparison op rev shadow "x") =
      some (pathMarks rev shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathComparison op rev shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathComparison op rev shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [pathComparison op rev shadow "x",pathComparison op rev shadow "n" "Int",
        pathComparison op rev shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem path_rejected (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathBody rev shadow "x") =
      some (pathMarks rev shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathBody rev shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (pathBody rev shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [pathBody rev shadow "x",pathBody rev shadow "n" "Int",
        pathBody rev shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone :=
  pair_rejected (.inr rfl) rev shadow

/-- The same initializer can no longer select x after a Boolean x
has hidden the incoming integer in the action scope. -/
theorem pair_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (pathComparison op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem path_hidden (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (pathBody rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none :=
  pair_hidden (.inr rfl) rev shadow

theorem pair_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := pathComparison op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (pathMarks rev shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := pair_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (pathComparison op rev shadow))
      (file := fileWith (pathComparison op rev shadow))
      (outer := ⟨112,233⟩) (pair_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (pathComparison op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

theorem path_complete (rev shadow : Bool) :
    let ss := pathBody rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (pathMarks rev shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 :=
  pair_complete (.inr rfl) rev shadow

/-- The sum reads the incoming x before the Boolean binding is pushed.
The next guard shadows that Boolean temporarily with an integer. -/
def sumOp (op : _root_.Surface.BinaryOp) (shadow : Bool) (fieldName := "n") (annotation := "Bool")
    (name := "x") : List SStmt :=
  match ActionTypes.statements shadow (some annotation) with
  | a :: c :: .let_ p ann _ _ :: rest =>
    let l := Expr.mk (.binary .add (ref name 135) (.mk (.int 1) ⟨137,138⟩)) ⟨135,138⟩
    let e := Expr.mk (.binary op l (ReceiverGuard.projection fieldName 139)) ⟨135,145⟩
    a :: c :: .let_ p ann e ⟨130,145⟩ :: rest
  | _ => []

def sumBody (shadow : Bool) (fieldName := "n") (annotation := "Bool")
    (name := "x") : List SStmt :=
  sumOp .lt shadow fieldName annotation name

def sumMarks (shadow : Bool) : Writes :=
  actionMarks shadow [(⟨135,136⟩,.number),(⟨137,138⟩,.number),(⟨135,138⟩,.number),
    (⟨139,143⟩,.state),(⟨139,145⟩,.number)] [(⟨135,136⟩,"x")]

theorem sum_gain (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.pathPick ⟨180,184⟩ DualTail.empty
      (sumBody shadow) = none := by
  cases shadow <;> rfl

theorem sumEq_gain (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.receiverPick ⟨180,184⟩ DualTail.empty
      (sumOp .eq shadow) = none := by
  cases shadow <;> rfl

theorem sumOp_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumOp op shadow) =
      some (sumMarks shadow,19) := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem sum_schedule (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumBody shadow) =
      some (sumMarks shadow,19) :=
  sumOp_schedule (.inl rfl) shadow

theorem sumOp_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ∃ src, Valid (graphWith (sumOp op shadow)) "demo" src ∧ src.size = ⟨74,9⟩ := by
  suffices h : (bounded (graphWith (sumOp op shadow)) "demo").map Source.size = some ⟨74,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases shadow <;> decide +kernel

theorem sum_valid (shadow : Bool) :
    ∃ src, Valid (graphWith (sumBody shadow)) "demo" src ∧ src.size = ⟨74,9⟩ :=
  sumOp_valid (.inl rfl) shadow

theorem sumOp_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumOp op shadow "x") =
      some (sumMarks shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumOp op shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumOp op shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [sumOp op shadow "x",sumOp op shadow "n" "Int",
        sumOp op shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem sum_rejected (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumBody shadow "x") =
      some (sumMarks shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumBody shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumBody shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [sumBody shadow "x",sumBody shadow "n" "Int",
        sumBody shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone :=
  sumOp_rejected (.inl rfl) shadow

theorem sumOp_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (sumOp op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem sum_hidden (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (sumBody shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none :=
  sumOp_hidden (.inl rfl) shadow

theorem sumOp_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let ss := sumOp op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (sumMarks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := sumOp_valid cmp shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (sumOp op shadow))
      (file := fileWith (sumOp op shadow))
      (outer := ⟨112,233⟩) (sumOp_schedule cmp shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (sumOp op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

theorem sum_complete (shadow : Bool) :
    let ss := sumBody shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (sumMarks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 :=
  sumOp_complete (.inl rfl) shadow

/-- The receiver comes first. The addition on the right must still read
the incoming integer even when the new Boolean has the same name. -/
def receiverOp (op : _root_.Surface.BinaryOp) (shadow : Bool) (fieldName := "n") (annotation := "Bool")
    (name := "x") : List SStmt :=
  match ActionTypes.statements shadow (some annotation) with
  | a :: c :: .let_ p ann _ _ :: rest =>
    let r := Expr.mk (.binary .add (ref name 142) (.mk (.int 1) ⟨144,145⟩)) ⟨142,145⟩
    let e := Expr.mk (.binary op (ReceiverGuard.projection fieldName 135) r) ⟨135,145⟩
    a :: c :: .let_ p ann e ⟨130,145⟩ :: rest
  | _ => []

def receiverSum (shadow : Bool) (fieldName := "n") (annotation := "Bool")
    (name := "x") : List SStmt :=
  receiverOp .lt shadow fieldName annotation name

def receiverMarks (shadow : Bool) : Writes :=
  actionMarks shadow [(⟨135,139⟩,.state),(⟨135,141⟩,.number),(⟨142,143⟩,.number),
    (⟨144,145⟩,.number),(⟨142,145⟩,.number)] [(⟨142,143⟩,"x")]

theorem receiverSum_gain (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.sumPick ⟨180,184⟩ DualTail.empty
      (receiverSum shadow) = none := by
  cases shadow <;> rfl

theorem receiverEq_gain (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.orderedPick ⟨180,184⟩ DualTail.empty
      (receiverOp .eq shadow) = none := by
  cases shadow <;> rfl

theorem receiverOp_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverOp op shadow) =
      some (receiverMarks shadow,19) := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem receiverSum_schedule (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverSum shadow) =
      some (receiverMarks shadow,19) :=
  receiverOp_schedule (.inl rfl) shadow

theorem receiverOp_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ∃ src, Valid (graphWith (receiverOp op shadow)) "demo" src ∧ src.size = ⟨74,9⟩ := by
  suffices h : (bounded (graphWith (receiverOp op shadow)) "demo").map Source.size = some ⟨74,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases shadow <;> decide +kernel

theorem receiverSum_valid (shadow : Bool) :
    ∃ src, Valid (graphWith (receiverSum shadow)) "demo" src ∧ src.size = ⟨74,9⟩ :=
  receiverOp_valid (.inl rfl) shadow

theorem receiverOp_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverOp op shadow "x") =
      some (receiverMarks shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverOp op shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverOp op shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [receiverOp op shadow "x",receiverOp op shadow "n" "Int",
        receiverOp op shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem receiverSum_rejected (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverSum shadow "x") =
      some (receiverMarks shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverSum shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (receiverSum shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [receiverSum shadow "x",receiverSum shadow "n" "Int",
        receiverSum shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone :=
  receiverOp_rejected (.inl rfl) shadow

theorem receiverOp_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (receiverOp op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem receiverSum_hidden (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (receiverSum shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none :=
  receiverOp_hidden (.inl rfl) shadow

theorem receiverOp_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let ss := receiverOp op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (receiverMarks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := receiverOp_valid cmp shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (receiverOp op shadow))
      (file := fileWith (receiverOp op shadow))
      (outer := ⟨112,233⟩) (receiverOp_schedule cmp shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (receiverOp op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

theorem receiverSum_complete (shadow : Bool) :
    let ss := receiverSum shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (receiverMarks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 :=
  receiverOp_complete (.inl rfl) shadow

/-- Both operands compute. The left reads the incoming x, even when the
Boolean being defined has that name. The right depends on the receiver. -/
def sums (op : _root_.Surface.BinaryOp) (shadow : Bool) (fieldName := "n")
    (annotation := "Bool") (name := "x") : List SStmt :=
  match ActionTypes.statements shadow (some annotation) with
  | a :: c :: .let_ p ann _ _ :: rest =>
    let l := Expr.mk (.binary .add (ref name 135) (.mk (.int 1) ⟨137,138⟩)) ⟨135,138⟩
    let r := Expr.mk (.binary .add (ReceiverGuard.projection fieldName 139)
      (.mk (.int 1) ⟨146,147⟩)) ⟨139,147⟩
    a :: c :: .let_ p ann (.mk (.binary op l r) ⟨135,147⟩) ⟨130,147⟩ :: rest
  | _ => []

def sumsMarks (shadow : Bool) : Writes :=
  actionMarks shadow [(⟨135,136⟩,.number),(⟨137,138⟩,.number),(⟨135,138⟩,.number),
    (⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨146,147⟩,.number),(⟨139,147⟩,.number)]
    [(⟨135,136⟩,"x")] ⟨135,147⟩

theorem sums_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.arithmeticPick ⟨180,184⟩ DualTail.empty
      (sums op shadow) = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem sums_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sums op shadow) =
      some (sumsMarks shadow,19) := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem sums_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ∃ src, Valid (graphWith (sums op shadow)) "demo" src ∧ src.size = ⟨76,9⟩ := by
  suffices h : (bounded (graphWith (sums op shadow)) "demo").map Source.size = some ⟨76,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases shadow <;> decide +kernel

theorem sums_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sums op shadow "x") =
      some (sumsMarks shadow,19) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sums op shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sums op shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [sums op shadow "x",sums op shadow "n" "Int",
        sums op shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem sums_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (sums op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem sums_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let ss := sums op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (sumsMarks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := sums_valid cmp shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (sums op shadow))
      (file := fileWith (sums op shadow))
      (outer := ⟨112,233⟩) (sums_schedule cmp shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (sums op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The group closes after the receiver sum. The incoming integer
remains visible until the enclosing Boolean initializer finishes. -/
def groups (op : _root_.Surface.BinaryOp) (shadow : Bool) (fieldName := "n")
    (annotation := "Bool") (name := "x") : List SStmt :=
  match ActionTypes.statements shadow (some annotation) with
  | a :: c :: .let_ p ann _ _ :: rest =>
    let l := Expr.mk (.binary .add (ref name 135) (.mk (.int 1) ⟨137,138⟩)) ⟨135,138⟩
    let r := Expr.mk (.binary .add (ReceiverGuard.projection fieldName 139)
      (.mk (.int 1) ⟨146,147⟩)) ⟨139,147⟩
    let group := Expr.mk (.block (.mk [] r ⟨138,148⟩)) ⟨138,148⟩
    a :: c :: .let_ p ann (.mk (.binary op l group) ⟨135,148⟩) ⟨130,148⟩ :: rest
  | _ => []

def groupsMarks (shadow : Bool) : Writes :=
  actionMarks shadow [(⟨135,136⟩,.number),(⟨137,138⟩,.number),(⟨135,138⟩,.number),
    (⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨146,147⟩,.number),(⟨139,147⟩,.number),
    (⟨138,148⟩,.number)]
    [(⟨135,136⟩,"x")] ⟨135,148⟩

theorem groups_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.bothPick ⟨180,184⟩ DualTail.empty
      (groups op shadow) = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem groups_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groups op shadow) =
      some (groupsMarks shadow,21) := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem groups_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ∃ src, Valid (graphWith (groups op shadow)) "demo" src ∧ src.size = ⟨78,11⟩ := by
  suffices h : (bounded (graphWith (groups op shadow)) "demo").map Source.size = some ⟨78,11⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases shadow <;> decide +kernel

theorem groups_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groups op shadow "x") =
      some (groupsMarks shadow,21) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groups op shadow "n" "Int") = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groups op shadow "n" "Bool" "y") = none ∧
    ∀ ss ∈ [groups op shadow "x",groups op shadow "n" "Int",
        groups op shadow "n" "Bool" "y"],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem groups_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (groups op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem groups_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let ss := groups op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (groupsMarks shadow) st ∧
      (∀ k, 21 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := groups_valid cmp shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (groups op shadow))
      (file := fileWith (groups op shadow))
      (outer := ⟨112,233⟩) (groups_schedule cmp shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (groups op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The typed integer shadows x only inside the subtraction's left
operand. Both subsequent reads of x see the original action integer. -/
def innerInt (op : _root_.Surface.BinaryOp) (shadow : Bool)
    (binder := "x") (other := "x") (annotation := "Int") (fieldName := "n") : List SStmt :=
  match ActionTypes.body shadow true with
  | a :: c :: .let_ p ann _ _ :: .require inner _ :: rest =>
    let i := 136 + annotation.utf8ByteSize
    let typed := _root_.Surface.Stmt.let_ (.mk (.path (path binder 135)) ⟨135,136⟩)
      (some (ty annotation 136)) (ReceiverGuard.projection fieldName i) ⟨135,i+6⟩
    let block := Expr.mk (.block (.mk [typed] (ref binder (i+6)) ⟨135,i+8⟩)) ⟨135,i+8⟩
    let l := Expr.mk (.binary .sub block (ref other (i+8))) ⟨135,i+9⟩
    let e := Expr.mk (.binary op l (ref "x" (i+9))) ⟨135,i+10⟩
    a :: c :: .let_ p ann e ⟨130,i+10⟩ :: .require inner ⟨i+10,166⟩ :: rest
  | _ => []

def innerIntMarks (shadow : Bool) : Writes :=
  actionMarks shadow [(⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨145,146⟩,.number),
    (⟨135,147⟩,.number),(⟨147,148⟩,.number),(⟨135,148⟩,.number),(⟨148,149⟩,.number)]
    [(⟨148,149⟩,"x"),(⟨147,148⟩,"x"),(⟨145,146⟩,"x")] ⟨135,149⟩

theorem innerInt_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.groupPick ⟨180,184⟩ DualTail.empty
      (innerInt op shadow) = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem innerInt_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (innerInt op shadow) =
      some (innerIntMarks shadow,24) := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem innerInt_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ∃ src, Valid (graphWith (innerInt op shadow)) "demo" src ∧ src.size = ⟨80,12⟩ := by
  suffices h : (bounded (graphWith (innerInt op shadow)) "demo").map Source.size = some ⟨80,12⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases shadow <;> decide +kernel

theorem innerInt_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let missing := innerInt op shadow "x" "x" "Int" "x"
    let wrong := innerInt op shadow "x" "x" "Bool"
    let leak := innerInt op shadow "t" "t"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (innerIntMarks shadow,24) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,wrong,leak],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing wrong leak
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem innerInt_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (innerInt op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem innerInt_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let ss := innerInt op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (innerIntMarks shadow) st ∧
      (∀ k, 24 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := innerInt_valid cmp shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (innerInt op shadow))
      (file := fileWith (innerInt op shadow))
      (outer := ⟨112,233⟩) (innerInt_schedule cmp shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (innerInt op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- An annotated integer captures the receiver. The Boolean binding
stays inside this operand. The sibling reads the outer action integer. -/
def mixedInner (op : _root_.Surface.BinaryOp) (shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") : List SStmt :=
  match ActionTypes.body shadow true with
  | a :: c :: .let_ p ann _ _ :: .require inner _ :: rest =>
    let typed := _root_.Surface.Stmt.let_ (.mk (.path (path "x" 135)) ⟨135,136⟩)
      (some (ty "Int" 136)) (ReceiverGuard.projection fieldName 139) ⟨135,145⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 145)) ⟨145,146⟩)
      none (.mk (.bool true) ⟨146,147⟩) ⟨145,147⟩
    let block := Expr.mk (.block (.mk [typed,flag] (ref last 147) ⟨135,149⟩)) ⟨135,149⟩
    let e := Expr.mk (.binary op block (ref other 149)) ⟨135,150⟩
    a :: c :: .let_ p ann e ⟨130,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def mixedInnerMarks (shadow : Bool) : Writes :=
  actionMarks shadow [(⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨146,147⟩,.flag),
    (⟨147,148⟩,.number),(⟨135,149⟩,.number),(⟨149,150⟩,.number)]
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x")] ⟨135,150⟩

theorem mixedInner_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.innerPick ⟨180,184⟩ DualTail.empty
      (mixedInner op shadow) = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem mixedInner_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (mixedInner op shadow) =
      some (mixedInnerMarks shadow,21) := by
  rcases cmp with rfl | rfl <;> cases shadow <;> rfl

theorem mixedInner_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    ∃ src, Valid (graphWith (mixedInner op shadow)) "demo" src ∧ src.size = ⟨81,11⟩ := by
  suffices h : (bounded (graphWith (mixedInner op shadow)) "demo").map Source.size = some ⟨81,11⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases shadow <;> decide +kernel

theorem mixedInner_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let missing := mixedInner op shadow "b" "x" "x" "x"
    let hidden := mixedInner op shadow "x"
    let wrong := mixedInner op shadow "b" "b"
    let leak := mixedInner op shadow "b" "x" "b"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (mixedInnerMarks shadow,21) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing hidden wrong leak
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem mixedInner_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (mixedInner op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem mixedInner_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (shadow : Bool) :
    let ss := mixedInner op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (mixedInnerMarks shadow) st ∧
      (∀ k, 21 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := mixedInner_valid cmp shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (mixedInner op shadow))
      (file := fileWith (mixedInner op shadow))
      (outer := ⟨112,233⟩) (mixedInner_schedule cmp shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (mixedInner op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Compare a receiver field inside a Boolean initializer. The following
integer copy reads the incoming x, then shadows it until the block exits. -/
def nestedTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ p ann _ _ :: .require inner _ :: rest =>
    let proj := ReceiverGuard.projection fieldName (if rev then 134 else 133)
    let i := if rev then 133 else 139
    let lit := Expr.mk (.int 2) ⟨i,i+1⟩
    let pair := if rev then (lit,proj) else (proj,lit)
    let test := Expr.mk (.binary op pair.1 pair.2) ⟨133,140⟩
    let stmts := [ActionLocals.binding binder 132 test,ActionLocals.binding "x" 140 (ref "x" 141)]
    let block := Expr.mk (.block (.mk stmts (ref last 146) ⟨132,148⟩)) ⟨132,148⟩
    let e := Expr.mk (.binary .lt block (ref other 148)) ⟨132,149⟩
    a :: c :: .let_ p ann e ⟨131,149⟩ :: .require inner ⟨149,166⟩ :: rest
  | _ => []

def nestedTestMarks (rev shadow : Bool) : Writes :=
  let f := if rev then 134 else 133
  let i := if rev then 133 else 139
  actionMarks shadow [(⟨f,f+4⟩,.state),(⟨f,f+6⟩,.number),(⟨i,i+1⟩,.number),
    (⟨133,140⟩,.flag),(⟨141,142⟩,.number),(⟨146,147⟩,.number),
    (⟨132,148⟩,.number),(⟨148,149⟩,.number)]
    [(⟨148,149⟩,"x"),(⟨146,147⟩,"x"),(⟨141,142⟩,"x")] ⟨132,149⟩

theorem nestedTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.mixedPick ⟨180,184⟩ DualTail.empty
      (nestedTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem nestedTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (nestedTest op rev shadow) =
      some (nestedTestMarks rev shadow,24) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem nestedTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (nestedTest op rev shadow)) "demo" src ∧ src.size = ⟨81,12⟩ := by
  suffices h : (bounded (graphWith (nestedTest op rev shadow)) "demo").map Source.size = some ⟨81,12⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem nestedTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := nestedTest op rev shadow "b" "x" "x" "x"
    let hidden := nestedTest op rev shadow "x"
    let wrong := nestedTest op rev shadow "b" "b"
    let leak := nestedTest op rev shadow "b" "x" "b"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (nestedTestMarks rev shadow,24) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing hidden wrong leak
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem nestedTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (nestedTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem nestedTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := nestedTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (nestedTestMarks rev shadow) st ∧
      (∀ k, 24 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := nestedTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (nestedTest op rev shadow))
      (file := fileWith (nestedTest op rev shadow))
      (outer := ⟨112,233⟩) (nestedTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (nestedTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- An annotated Boolean depends on the negated field test. The integer
copy reads the incoming x before rebinding it inside this operand. -/
def negatedTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") (annName := "Bool") :
    List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ p ann _ _ :: .require inner _ :: rest =>
    let proj := ReceiverGuard.projection fieldName (if rev then 139 else 138)
    let i := if rev then 138 else 144
    let lit := Expr.mk (.int 2) ⟨i,i+1⟩
    let pair := if rev then (lit,proj) else (proj,lit)
    let test := Expr.mk (.unary .not (.mk (.binary op pair.1 pair.2) ⟨138,145⟩)) ⟨137,145⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 132)) ⟨132,133⟩)
      (some (ty annName 133)) test ⟨132,145⟩
    let stmts := [flag,ActionLocals.binding "x" 145 (ref "x" 146)]
    let block := Expr.mk (.block (.mk stmts (ref last 147) ⟨132,149⟩)) ⟨132,149⟩
    let e := Expr.mk (.binary .lt block (ref other 149)) ⟨132,150⟩
    a :: c :: .let_ p ann e ⟨131,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def negatedTestMarks (rev shadow : Bool) : Writes :=
  let f := if rev then 139 else 138
  let i := if rev then 138 else 144
  actionMarks shadow [(⟨f,f+4⟩,.state),(⟨f,f+6⟩,.number),(⟨i,i+1⟩,.number),
    (⟨138,145⟩,.flag),(⟨137,145⟩,.flag),(⟨146,147⟩,.number),(⟨147,148⟩,.number),
    (⟨132,149⟩,.number),(⟨149,150⟩,.number)]
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x"),(⟨146,147⟩,"x")] ⟨132,150⟩

theorem negatedTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.fieldPick ⟨180,184⟩ DualTail.empty
      (negatedTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem negatedTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (negatedTest op rev shadow) =
      some (negatedTestMarks rev shadow,27) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem negatedTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (negatedTest op rev shadow)) "demo" src ∧ src.size = ⟨83,13⟩ := by
  suffices h : (bounded (graphWith (negatedTest op rev shadow)) "demo").map Source.size = some ⟨83,13⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem negatedTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := negatedTest op rev shadow "b" "x" "x" "x"
    let mismatch := negatedTest op rev shadow "b" "x" "x" "n" "Int"
    let hidden := negatedTest op rev shadow "x"
    let wrong := negatedTest op rev shadow "b" "b"
    let leak := negatedTest op rev shadow "b" "x" "b"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (negatedTestMarks rev shadow,27) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak,mismatch],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing mismatch hidden wrong leak
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem negatedTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (negatedTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem negatedTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := negatedTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (negatedTestMarks rev shadow) st ∧
      (∀ k, 27 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := negatedTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (negatedTest op rev shadow))
      (file := fileWith (negatedTest op rev shadow))
      (outer := ⟨112,233⟩) (negatedTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (negatedTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Both placements of a Boolean literal alongside a field comparison.
The operand block returns the outer integer after the annotated binding. -/
private def pairedTest (outer op : _root_.Surface.BinaryOp) (rev shadow mixed : Bool)
    (binder last other fieldName annName : String) : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let f := if rev then 138 else 139
    let i := if rev then 145 else 138
    let lit := if mixed then ref "x" i else Expr.mk (.bool true) ⟨i,i+1⟩
    let test := Expr.mk (.binary op (ReceiverGuard.projection fieldName f)
      (.mk (.int 2) ⟨f+6,f+7⟩)) ⟨f,f+7⟩
    let pair := if rev then (test,lit) else (lit,test)
    let e := Expr.mk (.binary outer pair.1 pair.2) ⟨138,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      (some (ty annName 130)) e ⟨129,146⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def joinedTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") (annName := "Bool") :
    List SStmt :=
  pairedTest .and op rev shadow false binder last other fieldName annName

def joinedTestMarks (rev shadow : Bool) : Writes :=
  let f := if rev then 138 else 139
  let i := if rev then 145 else 138
  let literal : TypeWrites := [(⟨i,i+1⟩,.flag)]
  let test : TypeWrites := [(⟨f,f+4⟩,.state),(⟨f,f+6⟩,.number),(⟨f+6,f+7⟩,.number),
    (⟨f,f+7⟩,.flag)]
  let visits := if rev then test ++ literal else literal ++ test
  actionMarks shadow (visits ++ [(⟨138,146⟩,.flag),(⟨147,148⟩,.number),
    (⟨129,149⟩,.number),(⟨149,150⟩,.number)])
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x")] ⟨129,150⟩

theorem joinedTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.negPick ⟨180,184⟩ DualTail.empty
      (joinedTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem joinedTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (joinedTest op rev shadow) =
      some (joinedTestMarks rev shadow,27) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem joinedTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (joinedTest op rev shadow)) "demo" src ∧ src.size = ⟨81,13⟩ := by
  suffices h : (bounded (graphWith (joinedTest op rev shadow)) "demo").map Source.size = some ⟨81,13⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem joinedTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := joinedTest op rev shadow "b" "x" "x" "x"
    let mismatch := joinedTest op rev shadow "b" "x" "x" "n" "Int"
    let hidden := joinedTest op rev shadow "x"
    let wrong := joinedTest op rev shadow "b" "b"
    let leak := joinedTest op rev shadow "b" "x" "b"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (joinedTestMarks rev shadow,27) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak,mismatch],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing mismatch hidden wrong leak
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem joinedTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (joinedTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem joinedTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := joinedTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (joinedTestMarks rev shadow) st ∧
      (∀ k, 27 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := joinedTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (joinedTest op rev shadow))
      (file := fileWith (joinedTest op rev shadow))
      (outer := ⟨112,233⟩) (joinedTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (joinedTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Equality has the same visits as conjunction for these two non-chain
operands. The mixed-sort neighbor replaces true with the incoming integer. -/
def equalTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") (annName := "Bool")
    (mixed := false) :
    List SStmt :=
  pairedTest .eq op rev shadow mixed binder last other fieldName annName

theorem equalTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.joinPick ⟨180,184⟩ DualTail.empty
      (equalTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem equalTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (equalTest op rev shadow) =
      some (joinedTestMarks rev shadow,27) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem equalTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (equalTest op rev shadow)) "demo" src ∧ src.size = ⟨81,13⟩ := by
  suffices h : (bounded (graphWith (equalTest op rev shadow)) "demo").map Source.size = some ⟨81,13⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem equalTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := equalTest op rev shadow "b" "x" "x" "x"
    let mismatch := equalTest op rev shadow "b" "x" "x" "n" "Int"
    let hidden := equalTest op rev shadow "x"
    let wrong := equalTest op rev shadow "b" "b"
    let leak := equalTest op rev shadow "b" "x" "b"
    let mixed := equalTest op rev shadow (mixed := true)
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mixed = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (joinedTestMarks rev shadow,27) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak,mismatch,mixed],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing mismatch hidden wrong leak mixed
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem equalTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (equalTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem equalTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := equalTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (joinedTestMarks rev shadow) st ∧
      (∀ k, 27 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := equalTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (equalTest op rev shadow))
      (file := fileWith (equalTest op rev shadow))
      (outer := ⟨112,233⟩) (equalTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (equalTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The grouped comparison is checked under the incoming integer binding.
Its operand block returns that integer before checking the sibling. -/
def groupTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") (annName := "Bool") :
    List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let f := if rev then 139 else 138
    let i := if rev then 138 else 144
    let lit := Expr.mk (.int 2) ⟨i,i+1⟩
    let col := ReceiverGuard.projection fieldName f
    let pair := if rev then (lit,col) else (col,lit)
    let test := Expr.mk (.binary op pair.1 pair.2) ⟨138,145⟩
    let e := Expr.mk (.block (.mk [] test ⟨137,146⟩)) ⟨137,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      (some (ty annName 130)) e ⟨129,146⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def groupTestMarks (rev shadow : Bool) : Writes :=
  let f := if rev then 139 else 138
  let i := if rev then 138 else 144
  actionMarks shadow [(⟨f,f+4⟩,.state),(⟨f,f+6⟩,.number),(⟨i,i+1⟩,.number),
    (⟨138,145⟩,.flag),(⟨137,146⟩,.flag),(⟨147,148⟩,.number),
    (⟨129,149⟩,.number),(⟨149,150⟩,.number)]
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x")] ⟨129,150⟩

theorem groupTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.equalPick ⟨180,184⟩ DualTail.empty
      (groupTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem groupTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groupTest op rev shadow) =
      some (groupTestMarks rev shadow,27) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem groupTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (groupTest op rev shadow)) "demo" src ∧ src.size = ⟨81,14⟩ := by
  suffices h : (bounded (graphWith (groupTest op rev shadow)) "demo").map Source.size = some ⟨81,14⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem groupTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := groupTest op rev shadow "b" "x" "x" "x"
    let mismatch := groupTest op rev shadow "b" "x" "x" "n" "Int"
    let hidden := groupTest op rev shadow "x"
    let wrong := groupTest op rev shadow "b" "b"
    let leak := groupTest op rev shadow "b" "x" "b"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (groupTestMarks rev shadow,27) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak,mismatch],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing mismatch hidden wrong leak
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem groupTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (groupTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem groupTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := groupTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (groupTestMarks rev shadow) st ∧
      (∀ k, 27 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := groupTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (groupTest op rev shadow))
      (file := fileWith (groupTest op rev shadow))
      (outer := ⟨112,233⟩) (groupTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (groupTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The inner copy reads the incoming x. Only the comparison can use t.
The integer block tail and its sibling must still see the original x. -/
def localTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n") (annName := "Bool")
    (sourceName := "x") (innerName := "t") (useName := "t") :
    List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let f := if rev then 139 else 138
    let i := if rev then 138 else 144
    let copy := _root_.Surface.Stmt.let_ (.mk (.path (path innerName 135)) ⟨135,136⟩)
      none (ref sourceName 136) ⟨135,137⟩
    let use := ref useName i
    let col := ReceiverGuard.projection fieldName f
    let pair := if rev then (use,col) else (col,use)
    let test := Expr.mk (.binary op pair.1 pair.2) ⟨138,145⟩
    let e := Expr.mk (.block (.mk [copy] test ⟨134,146⟩)) ⟨134,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      (some (ty annName 130)) e ⟨129,147⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def localTestMarks (rev shadow : Bool) : Writes :=
  let i := if rev then 138 else 144
  let pair : TypeWrites := if rev then
      [(⟨138,139⟩,.number),(⟨139,143⟩,.state),(⟨139,145⟩,.number)]
    else [(⟨138,142⟩,.state),(⟨138,144⟩,.number),(⟨144,145⟩,.number)]
  actionMarks shadow ([(⟨136,137⟩,.number)] ++ pair ++
    [(⟨138,145⟩,.flag),(⟨134,146⟩,.flag),(⟨147,148⟩,.number),
     (⟨129,149⟩,.number),(⟨149,150⟩,.number)])
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x"),(⟨i,i+1⟩,"t"),(⟨136,137⟩,"x")] ⟨129,150⟩

theorem localTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.groupedPick ⟨180,184⟩ DualTail.empty
      (localTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem localTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (localTest op rev shadow) =
      some (localTestMarks rev shadow,30) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem localTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (localTest op rev shadow)) "demo" src ∧ src.size = ⟨84,14⟩ := by
  suffices h : (bounded (graphWith (localTest op rev shadow)) "demo").map Source.size = some ⟨84,14⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem localTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := localTest op rev shadow "b" "x" "x" "x"
    let mismatch := localTest op rev shadow "b" "x" "x" "n" "Int"
    let hidden := localTest op rev shadow "x"
    let wrong := localTest op rev shadow "b" "b"
    let leak := localTest op rev shadow "b" "x" "b"
    let early := localTest op rev shadow "b" "x" "x" "n" "Bool" "t"
    let tail := localTest op rev shadow "b" "t"
    let sibling := localTest op rev shadow "b" "x" "t"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (localTestMarks rev shadow,30) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty early = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty tail = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty sibling = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak,mismatch,early,tail,sibling],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing mismatch hidden wrong leak early tail sibling
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem localTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (localTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem localTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .lt ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := localTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (localTestMarks rev shadow) st ∧
      (∀ k, 30 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := localTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (localTest op rev shadow))
      (file := fileWith (localTest op rev shadow))
      (outer := ⟨112,233⟩) (localTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (localTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The Boolean local and the receiver occur in the same formula. Swapping
the children also moves the use span, keeping the source order explicit. -/
def leafTest (op : _root_.Surface.BinaryOp) (rev shadow : Bool)
    (binder := "b") (last := "x") (other := "x") (fieldName := "n")
    (useName := "t") (early := false) (innerName := "t") : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let f := if rev then 134 else 137
    let i := if rev then 144 else 134
    let value := if early then ref innerName 131 else Expr.mk (.bool true) ⟨131,132⟩
    let copy := _root_.Surface.Stmt.let_ (.mk (.path (path innerName 130)) ⟨130,131⟩)
      none value ⟨130,132⟩
    let test := Expr.mk (.binary .lt (ReceiverGuard.projection fieldName f)
      (.mk (.int 2) ⟨f+6,f+7⟩)) ⟨f,f+7⟩
    let use := ref useName i
    let pair := if rev then (test,use) else (use,test)
    let body := Expr.mk (.binary op pair.1 pair.2) ⟨134,145⟩
    let e := Expr.mk (.block (.mk [copy] body ⟨130,146⟩)) ⟨130,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      none e ⟨129,147⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def leafTestMarks (rev shadow : Bool) : Writes :=
  let f := if rev then 134 else 137
  let i := if rev then 144 else 134
  let test : TypeWrites := [(⟨f,f+4⟩,.state),(⟨f,f+6⟩,.number),
    (⟨f+6,f+7⟩,.number),(⟨f,f+7⟩,.flag)]
  let use : TypeWrites := [(⟨i,i+1⟩,.flag)]
  actionMarks shadow ([(⟨131,132⟩,.flag)] ++ (if rev then test ++ use else use ++ test) ++
    [(⟨134,145⟩,.flag),(⟨130,146⟩,.flag),(⟨147,148⟩,.number),
     (⟨129,149⟩,.number),(⟨149,150⟩,.number)])
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x"),(⟨i,i+1⟩,"t")] ⟨129,150⟩

theorem leafTest_gain {op : _root_.Surface.BinaryOp} (cmp : op = .and ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyzeWith ActionScope.boundPick ⟨180,184⟩ DualTail.empty
      (leafTest op rev shadow) = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem leafTest_schedule {op : _root_.Surface.BinaryOp} (cmp : op = .and ∨ op = .eq)
    (rev shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (leafTest op rev shadow) =
      some (leafTestMarks rev shadow,33) := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> rfl

theorem leafTest_valid {op : _root_.Surface.BinaryOp} (cmp : op = .and ∨ op = .eq)
    (rev shadow : Bool) :
    ∃ src, Valid (graphWith (leafTest op rev shadow)) "demo" src ∧ src.size = ⟨85,15⟩ := by
  suffices h : (bounded (graphWith (leafTest op rev shadow)) "demo").map Source.size = some ⟨85,15⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> decide +kernel

theorem leafTest_rejected {op : _root_.Surface.BinaryOp} (cmp : op = .and ∨ op = .eq)
    (rev shadow : Bool) :
    let missing := leafTest op rev shadow "b" "x" "x" "x"
    let mismatch := leafTest op rev shadow "b" "x" "x" "n" "x"
    let hidden := leafTest op rev shadow "x"
    let wrong := leafTest op rev shadow "b" "b"
    let leak := leafTest op rev shadow "b" "x" "b"
    let early := leafTest op rev shadow "b" "x" "x" "n" "t" true
    let tail := leafTest op rev shadow "b" "t"
    let sibling := leafTest op rev shadow "b" "x" "t"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty missing = some (leafTestMarks rev shadow,33) ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty mismatch = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty hidden = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty wrong = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty leak = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty early = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty tail = none ∧
    ActionScope.analyze ⟨180,184⟩ DualTail.empty sibling = none ∧
    ∀ ss ∈ [missing,hidden,wrong,leak,mismatch,early,tail,sibling],
      wellFormed (graphWith ss) ∧ (read (graphWith ss) "demo").isNone := by
  intro missing mismatch hidden wrong leak early tail sibling
  simp only [List.forall_mem_cons]
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem leafTest_hidden {op : _root_.Surface.BinaryOp} (cmp : op = .and ∨ op = .eq)
    (rev shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (leafTest op rev shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  rcases cmp with rfl | rfl <;> cases rev <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem leafTest_complete {op : _root_.Surface.BinaryOp} (cmp : op = .and ∨ op = .eq)
    (rev shadow : Bool) :
    let ss := leafTest op rev shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (leafTestMarks rev shadow) st ∧
      (∀ k, 33 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := leafTest_valid cmp rev shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (leafTest op rev shadow))
      (file := fileWith (leafTest op rev shadow))
      (outer := ⟨112,233⟩) (leafTest_schedule cmp rev shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (leafTest op rev shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A nonempty block is the operand itself. Its initializer reads
the incoming x, t stays internal, and both outer reads resolve to x. -/
inductive Wrapper where
  | neg | conj | equal

def wrapped (op : Wrapper) (shadow : Bool) (binder := "b") (last := "x")
    (other := "x") (fieldName := "n") (initial := "x") (wrong := false) : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let value := if wrong then Expr.mk (.bool true) ⟨132,133⟩ else ref initial 132
    let copy := _root_.Surface.Stmt.let_ (.mk (.path (path "t" 131)) ⟨131,132⟩)
      none value ⟨131,133⟩
    let test := Expr.mk (.binary .lt (ReceiverGuard.projection fieldName 137)
      (ref "t" 143)) ⟨137,144⟩
    let innerBlock := Expr.mk (.block (.mk [copy] test ⟨131,146⟩)) ⟨131,146⟩
    let lit := Expr.mk (.bool true) ⟨130,131⟩
    let e := match op with
      | .neg => Expr.mk (.unary .not innerBlock) ⟨130,146⟩
      | .conj => .mk (.binary .and lit innerBlock) ⟨130,146⟩
      | .equal => .mk (.binary .eq lit innerBlock) ⟨130,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      none e ⟨129,147⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def wrappedMarks (op : Wrapper) (shadow : Bool) : Writes :=
  let first : TypeWrites := match op with
    | .neg => []
    | _ => [(⟨130,131⟩,.flag)]
  actionMarks shadow (first ++
    [(⟨132,133⟩,.number),(⟨137,141⟩,.state),(⟨137,143⟩,.number),
     (⟨143,144⟩,.number),(⟨137,144⟩,.flag),(⟨131,146⟩,.flag),
     (⟨130,146⟩,.flag),(⟨147,148⟩,.number),(⟨129,149⟩,.number),(⟨149,150⟩,.number)])
    [(⟨149,150⟩,"x"),(⟨147,148⟩,"x"),(⟨143,144⟩,"t"),(⟨132,133⟩,"x")] ⟨129,150⟩

def wrappedSize : Wrapper → Size
  | .neg => ⟨84,15⟩
  | _ => ⟨85,15⟩

theorem wrapped_gain (op : Wrapper) (shadow : Bool) :
    ActionScope.analyzeWith ActionScope.leafPick ⟨180,184⟩ DualTail.empty
      (wrapped op shadow) = none := by
  cases op <;> cases shadow <;> rfl

theorem wrapped_schedule (op : Wrapper) (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (wrapped op shadow) =
      some (wrappedMarks op shadow,33) := by
  cases op <;> cases shadow <;> rfl

theorem wrapped_valid (op : Wrapper) (shadow : Bool) :
    ∃ src, Valid (graphWith (wrapped op shadow)) "demo" src ∧ src.size = wrappedSize op := by
  suffices h : (bounded (graphWith (wrapped op shadow)) "demo").map Source.size = some (wrappedSize op) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases op <;> cases shadow <;> decide +kernel

theorem wrapped_hidden (op : Wrapper) (shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (wrapped op shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  cases op <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem wrapped_complete (op : Wrapper) (shadow : Bool) :
    let ss := wrapped op shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (wrappedMarks op shadow) st ∧
      (∀ k, 33 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := wrapped_valid op shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (wrapped op shadow))
      (file := fileWith (wrapped op shadow))
      (outer := ⟨112,233⟩) (wrapped_schedule op shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (wrapped op shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A grouped local and a second application with a shadowing copy.
Only the latter has an inner statement. Both must restore numeric x
before reading the enclosing block tail and the comparison sibling. -/
def numericBlock (copy shadow : Bool) (binder := "b") (last := "x")
    (other := "x") (fieldName := "n") (initial := "x") (wrong := false)
    (useName := "t") : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let value := if wrong then Expr.mk (.bool true) ⟨132,133⟩ else ref initial 132
    let first := _root_.Surface.Stmt.let_ (.mk (.path (path "t" 131)) ⟨131,132⟩)
      none value ⟨131,133⟩
    let (stmts,tail,stop) := if copy then
        ([_root_.Surface.Stmt.let_ (.mk (.path (path "x" 141)) ⟨141,142⟩)
          none (ref useName 142) ⟨141,143⟩],ref "x" 143,145)
      else ([],ref useName 142,144)
    let operand := Expr.mk (.block (.mk stmts tail ⟨141,stop⟩)) ⟨141,stop⟩
    let test := Expr.mk (.binary .lt (ReceiverGuard.projection fieldName 135) operand) ⟨135,stop⟩
    let start := if copy then 130 else 131
    let body := Expr.mk (.block (.mk [first] test ⟨start,146⟩)) ⟨start,146⟩
    let e := if copy then body else Expr.mk (.unary .not body) ⟨130,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      none e ⟨129,147⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def numericBlockMarks (copy shadow : Bool) : Writes :=
  let inner : TypeWrites := if copy then
      [(⟨143,144⟩,.number),(⟨141,145⟩,.number),(⟨135,145⟩,.flag)]
    else [(⟨141,144⟩,.number),(⟨135,144⟩,.flag),(⟨131,146⟩,.flag)]
  let useX : LocalWrites := if copy then [(⟨143,144⟩,"x")] else []
  actionMarks shadow
    ([(⟨132,133⟩,.number),(⟨135,139⟩,.state),(⟨135,141⟩,.number),(⟨142,143⟩,.number)] ++
     inner ++ [(⟨130,146⟩,.flag),(⟨147,148⟩,.number),(⟨129,149⟩,.number),(⟨149,150⟩,.number)])
    ([(⟨149,150⟩,"x"),(⟨147,148⟩,"x")] ++ useX ++ [(⟨142,143⟩,"t"),(⟨132,133⟩,"x")]) ⟨129,150⟩

def numericBlockSize (copy : Bool) : Size := ⟨if copy then 88 else 86,16⟩

theorem numericBlock_gain (copy shadow : Bool) :
    ActionScope.analyzeWith ActionScope.operatorPick ⟨180,184⟩ DualTail.empty
      (numericBlock copy shadow) = none := by
  cases copy <;> cases shadow <;> rfl

theorem numericBlock_schedule (copy shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (numericBlock copy shadow) =
      some (numericBlockMarks copy shadow,33) := by
  cases copy <;> cases shadow <;> rfl

theorem numericBlock_valid (copy shadow : Bool) :
    ∃ src, Valid (graphWith (numericBlock copy shadow)) "demo" src ∧ src.size = numericBlockSize copy := by
  suffices h : (bounded (graphWith (numericBlock copy shadow)) "demo").map Source.size = some (numericBlockSize copy) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases copy <;> cases shadow <;> decide +kernel

theorem numericBlock_hidden (copy shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (numericBlock copy shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  cases copy <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem numericBlock_complete (copy shadow : Bool) :
    let ss := numericBlock copy shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (numericBlockMarks copy shadow) st ∧
      (∀ k, 33 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := numericBlock_valid copy shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (numericBlock copy shadow))
      (file := fileWith (numericBlock copy shadow))
      (outer := ⟨112,233⟩) (numericBlock_schedule copy shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (numericBlock copy shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Grouped and scoped numeric initializers inside a Boolean block.
The nested copy's local u must disappear before the comparison. -/
def numericInit (copy shadow : Bool) (binder := "b") (last := "x")
    (other := "x") (fieldName := "n") (initial := "x") (wrong := false)
    (useName := "t") : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ ann _ _ :: .require inner _ :: rest =>
    let p := Pattern.mk (.path (path (ActionLocals.localName shadow) 128)) ⟨128,129⟩
    let value := if wrong then Expr.mk (.bool true) ⟨133,134⟩ else ref initial 133
    let (ss,tail,stop) := if copy then
        ([_root_.Surface.Stmt.let_ (.mk (.path (path "u" 132)) ⟨132,133⟩)
          none value ⟨132,134⟩],ref "u" 134,136)
      else ([],value,135)
    let init := Expr.mk (.block (.mk ss tail ⟨132,stop⟩)) ⟨132,stop⟩
    let first := _root_.Surface.Stmt.let_ (.mk (.path (path "t" 131)) ⟨131,132⟩)
      none init ⟨131,stop⟩
    let test := Expr.mk (.binary .lt (ReceiverGuard.projection fieldName 136) (ref useName 142)) ⟨136,143⟩
    let start := if copy then 130 else 131
    let body := Expr.mk (.block (.mk [first] test ⟨start,146⟩)) ⟨start,146⟩
    let e := if copy then body else Expr.mk (.unary .not body) ⟨130,146⟩
    let flag := _root_.Surface.Stmt.let_ (.mk (.path (path binder 129)) ⟨129,130⟩)
      none e ⟨129,147⟩
    let block := Expr.mk (.block (.mk [flag] (ref last 147) ⟨129,149⟩)) ⟨129,149⟩
    let cmp := Expr.mk (.binary .lt block (ref other 149)) ⟨129,150⟩
    a :: c :: .let_ p ann cmp ⟨128,150⟩ :: .require inner ⟨150,166⟩ :: rest
  | _ => []

def numericInitMarks (copy shadow : Bool) : Writes :=
  let init : TypeWrites := if copy then [(⟨134,135⟩,.number),(⟨132,136⟩,.number)]
    else [(⟨132,135⟩,.number)]
  let body : TypeWrites := if copy then [] else [(⟨131,146⟩,.flag)]
  let useU : LocalWrites := if copy then [(⟨134,135⟩,"u")] else []
  actionMarks shadow
    ([(⟨133,134⟩,.number)] ++ init ++
     [(⟨136,140⟩,.state),(⟨136,142⟩,.number),(⟨142,143⟩,.number),(⟨136,143⟩,.flag)] ++
     body ++ [(⟨130,146⟩,.flag),(⟨147,148⟩,.number),(⟨129,149⟩,.number),(⟨149,150⟩,.number)])
    ([(⟨149,150⟩,"x"),(⟨147,148⟩,"x"),(⟨142,143⟩,"t")] ++ useU ++ [(⟨133,134⟩,"x")]) ⟨129,150⟩

def numericInitBudget (copy : Bool) : Nat := if copy then 30 else 33

theorem numericInit_gain (copy shadow : Bool) :
    ActionScope.analyzeWith ActionScope.comparisonPick ⟨180,184⟩ DualTail.empty
      (numericInit copy shadow) = none := by
  cases copy <;> cases shadow <;> rfl

theorem numericInit_schedule (copy shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (numericInit copy shadow) =
      some (numericInitMarks copy shadow,numericInitBudget copy) := by
  cases copy <;> cases shadow <;> rfl

theorem numericInit_valid (copy shadow : Bool) :
    ∃ src, Valid (graphWith (numericInit copy shadow)) "demo" src ∧ src.size = numericBlockSize copy := by
  suffices h : (bounded (graphWith (numericInit copy shadow)) "demo").map Source.size = some (numericBlockSize copy) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases copy <;> cases shadow <;> decide +kernel

theorem numericInit_hidden (copy shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (numericInit copy shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  cases copy <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem numericInit_complete (copy shadow : Bool) :
    let ss := numericInit copy shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (numericInitMarks copy shadow) st ∧
      (∀ k, numericInitBudget copy ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := numericInit_valid copy shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (numericInit copy shadow))
      (file := fileWith (numericInit copy shadow))
      (outer := ⟨112,233⟩) (numericInit_schedule copy shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (numericInit copy shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A direct action let reads the old integer before binding the Boolean.
The optional inner copy must disappear when the grouped value returns. -/
def directInit (copy shadow : Bool) (fieldName := "n") (initial := "x")
    (wrong := false) (useName := "t")
    (last : Option String := none) : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: .let_ _ _ _ _ :: .require inner _ :: .require _ pos :: rest =>
    let name := ActionLocals.localName shadow
    let p := Pattern.mk (.path (path name 128)) ⟨128,129⟩
    let value := if wrong then Expr.mk (.bool true) ⟨133,134⟩ else ref initial 133
    let (ss,tail,stop) := if copy then
        ([_root_.Surface.Stmt.let_ (.mk (.path (path "u" 132)) ⟨132,133⟩)
          none value ⟨132,134⟩],ref "u" 134,136)
      else ([],value,135)
    let init := Expr.mk (.block (.mk ss tail ⟨132,stop⟩)) ⟨132,stop⟩
    let first := _root_.Surface.Stmt.let_ (.mk (.path (path "t" 131)) ⟨131,132⟩)
      none init ⟨131,stop⟩
    let test := Expr.mk (.binary .lt (ReceiverGuard.projection fieldName 136) (ref useName 142)) ⟨136,143⟩
    let body := Expr.mk (.block (.mk [first] test ⟨131,146⟩)) ⟨131,146⟩
    let e := Expr.mk (.unary .not body) ⟨130,146⟩
    a :: c :: .let_ p none e ⟨128,150⟩ ::
      .require inner ⟨150,166⟩ :: .require (ref (last.getD name) 171) pos :: rest
  | _ => []

def directInitMarks (copy shadow : Bool) : Writes :=
  let init : TypeWrites := if copy then [(⟨134,135⟩,.number),(⟨132,136⟩,.number)]
    else [(⟨132,135⟩,.number)]
  let useU : LocalWrites := if copy then [(⟨134,135⟩,"u")] else []
  actionMarks shadow
    ([(⟨133,134⟩,.number)] ++ init ++
     [(⟨136,140⟩,.state),(⟨136,142⟩,.number),(⟨142,143⟩,.number),(⟨136,143⟩,.flag),
      (⟨131,146⟩,.flag)])
    ([(⟨142,143⟩,"t")] ++ useU ++ [(⟨133,134⟩,"x")]) ⟨130,146⟩

def directInitSize (copy : Bool) : Size := if copy then ⟨82,13⟩ else ⟨79,12⟩

theorem directInit_gain (copy shadow : Bool) :
    ActionScope.analyzeWith ActionScope.nestedPick ⟨180,184⟩ DualTail.empty
      (directInit copy shadow) = none := by
  cases copy <;> cases shadow <;> rfl

theorem directInit_schedule (copy shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (directInit copy shadow) =
      some (directInitMarks copy shadow,24) := by
  cases copy <;> cases shadow <;> rfl

theorem directInit_valid (copy shadow : Bool) :
    ∃ src, Valid (graphWith (directInit copy shadow)) "demo" src ∧ src.size = directInitSize copy := by
  suffices h : (bounded (graphWith (directInit copy shadow)) "demo").map Source.size = some (directInitSize copy) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases copy <;> cases shadow <;> decide +kernel

theorem directInit_hidden (copy shadow : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (directInit copy shadow).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  cases copy <;> cases shadow <;> exact ⟨rfl,rfl⟩

theorem directInit_complete (copy shadow : Bool) :
    let ss := directInit copy shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (directInitMarks copy shadow) st ∧
      (∀ k, 24 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := directInit_valid copy shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (directInit copy shadow))
      (file := fileWith (directInit copy shadow))
      (outer := ⟨112,233⟩) (directInit_schedule copy shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (directInit copy shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Direct require in the action scope. The inner binder may shadow
the incoming integer. A following guard can only see the outer x. -/
def directGuard (shadow later : Bool) (fieldName := "n") (initial := "x")
    (wrong := false) (useName last : Option String := none) : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: _ =>
    let name := if shadow then "x" else "t"
    let value := if wrong then Expr.mk (.bool true) ⟨133,134⟩ else ref initial 133
    let init := Expr.mk (.block (.mk [] value ⟨132,135⟩)) ⟨132,135⟩
    let first := ActionLocals.binding name 131 init
    let test := Expr.mk (.binary .lt (ReceiverGuard.projection fieldName 136)
      (ref (useName.getD name) 142)) ⟨136,143⟩
    let body := Expr.mk (.block (.mk [first] test ⟨131,146⟩)) ⟨131,146⟩
    let e := Expr.mk (.unary .not body) ⟨130,146⟩
    let next := _root_.Surface.Stmt.require (ActionLocals.test (last.getD "x") 158 false) ⟨150,166⟩
    a :: c :: .require e ⟨128,150⟩ :: (if later then [next] else [])
  | _ => []

def directGuardMarks (shadow later : Bool) : Writes :=
  let name := if shadow then "x" else "t"
  let extra : TypeWrites := if later then
      [(⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag)] else []
  let reads : LocalWrites := if later then [(⟨158,159⟩,"x")] else []
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨133,134⟩,.number),(⟨132,135⟩,.number),(⟨136,140⟩,.state),(⟨136,142⟩,.number),
     (⟨142,143⟩,.number),(⟨136,143⟩,.flag),(⟨131,146⟩,.flag),(⟨130,146⟩,.flag)] ++
    extra ++ [(⟨180,184⟩,.state)]
  ⟨types.reverse,reads ++ [(⟨142,143⟩,name),(⟨133,134⟩,"x"),(⟨122,123⟩,"x")]⟩

def directGuardSize (later : Bool) : Size := if later then ⟨71,12⟩ else ⟨67,12⟩

theorem directGuard_gain (shadow later : Bool) :
    ActionScope.scanUsing (Annotated.typedPick 16) ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (directGuard shadow later) = none := by
  cases shadow <;> cases later <;> rfl

theorem directGuard_schedule (shadow later : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (directGuard shadow later) =
      some (directGuardMarks shadow later,23) := by
  cases shadow <;> cases later <;> rfl

theorem directGuard_valid (shadow later : Bool) :
    ∃ src, Valid (graphWith (directGuard shadow later)) "demo" src ∧ src.size = directGuardSize later := by
  suffices h : (bounded (graphWith (directGuard shadow later)) "demo").map Source.size = some (directGuardSize later) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases later <;> decide +kernel

theorem directGuard_hidden (shadow later : Bool) :
    let incoming := DualTail.push DualTail.empty "x" .num
    let hidden := DualTail.push incoming "x" .flag
    let suffix := (directGuard shadow later).drop 2
    (ActionScope.analyze ⟨180,184⟩ incoming suffix).isSome ∧
      ActionScope.analyze ⟨180,184⟩ hidden suffix = none := by
  cases shadow <;> cases later <;> exact ⟨rfl,rfl⟩

theorem directGuard_complete (shadow later : Bool) :
    let ss := directGuard shadow later
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (directGuardMarks shadow later) st ∧
      (∀ k, 23 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := directGuard_valid shadow later
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (directGuard shadow later))
      (file := fileWith (directGuard shadow later))
      (outer := ⟨112,233⟩) (directGuard_schedule shadow later) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (directGuard shadow later))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A plain or explicitly typed field binding between two guards. -/
def projected (shadow : Bool) (f := "n") (ann : Option String := none)
    (last : Option String := none) : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: _ =>
    let name := ActionLocals.localName shadow
    let p := Pattern.mk (.path (path name 131)) ⟨131,132⟩
    [a,c,.let_ p (ann.map fun x => ty x 132) (ReceiverGuard.projection f 136) ⟨131,142⟩,
      .require (ActionLocals.test (last.getD name) 158 false) ⟨150,166⟩]
  | _ => []

def projectionBody (shadow annotated : Bool) (f := "n") :=
  projected shadow f (if annotated then some "Int" else none)

def projectionMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨136,140⟩,.state),(⟨136,142⟩,.number),(⟨158,159⟩,.number),(⟨162,163⟩,.number),
     (⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨122,123⟩,"x")]⟩

def projectionSize (annotated : Bool) : Size := if annotated then ⟨63,8⟩ else ⟨62,8⟩

theorem projection_gain (shadow annotated : Bool) :
    ActionScope.beforeProjection ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (projectionBody shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem projection_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (projectionBody shadow annotated) =
      some (projectionMarks shadow,13) := by
  cases shadow <;> cases annotated <;> rfl

theorem projection_wrong (shadow annotated : Bool) :
    let bad := projectionBody shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (projectionMarks shadow,13) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem projection_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (projectionBody shadow annotated)) "demo" src ∧ src.size = projectionSize annotated := by
  suffices h : (bounded (graphWith (projectionBody shadow annotated)) "demo").map Source.size = some (projectionSize annotated) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem projection_complete (shadow annotated : Bool) :
    let ss := projectionBody shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (projectionMarks shadow) st ∧
      (∀ k, 13 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := projection_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (projectionBody shadow annotated))
      (file := fileWith (projectionBody shadow annotated))
      (outer := ⟨112,233⟩) (projection_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (projectionBody shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

def adjacent (shadow aliasState : Bool) (f := "n") (last : Option String := none) : List SStmt :=
  match ActionTypes.body shadow false with
  | a :: c :: _ =>
    let name := ActionLocals.localName shadow
    let self := Expr.mk .selfValue ⟨136,140⟩
    let group := Expr.mk (.block (.mk [] self ⟨135,141⟩)) ⟨135,141⟩
    let init := if aliasState then self else
        Expr.mk (.field group (ident f 142)) ⟨135,143⟩
    let lhs := Expr.mk (.field (ref (last.getD name) 158) (ident f 160)) ⟨158,161⟩
    let cond := if aliasState then
        Expr.mk (.binary .lt lhs (.mk (.int 2) ⟨163,164⟩)) ⟨158,164⟩
      else ActionLocals.test (last.getD name) 158 false
    [a,c,ActionLocals.binding name 131 init, .require cond ⟨150,166⟩]
  | _ => []


def adjacentMarks (shadow aliasState : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨136,140⟩,.state)] ++
    (if aliasState then
       [(⟨158,159⟩,.state),(⟨158,161⟩,.number),(⟨163,164⟩,.number),(⟨158,164⟩,.flag)]
     else
       [(⟨135,141⟩,.state),(⟨135,143⟩,.number),(⟨158,159⟩,.number),
        (⟨162,163⟩,.number),(⟨158,163⟩,.flag)]) ++ [(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨122,123⟩,"x")]⟩

def adjacentSize (aliasState : Bool) : Size := if aliasState then ⟨62,8⟩ else ⟨64,9⟩

def adjacentBudget (aliasState : Bool) : Nat := if aliasState then 16 else 15

theorem adjacent_gain (shadow aliasState : Bool) :
    ActionScope.beforeReceivers ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (adjacent shadow aliasState) = none := by
  cases shadow <;> cases aliasState <;> rfl

theorem adjacent_schedule (shadow aliasState : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (adjacent shadow aliasState) =
      some (adjacentMarks shadow aliasState,adjacentBudget aliasState) := by
  cases shadow <;> cases aliasState <;> rfl

theorem adjacent_wrong (shadow aliasState : Bool) :
    let bad := adjacent shadow aliasState "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (adjacentMarks shadow aliasState,adjacentBudget aliasState) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases aliasState <;> exact ⟨rfl,by decide +kernel⟩

theorem adjacent_valid (shadow aliasState : Bool) :
    ∃ src, Valid (graphWith (adjacent shadow aliasState)) "demo" src ∧ src.size = adjacentSize aliasState := by
  suffices h : (bounded (graphWith (adjacent shadow aliasState)) "demo").map Source.size = some (adjacentSize aliasState) by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases aliasState <;> decide +kernel

theorem adjacent_complete (shadow aliasState : Bool) :
    let ss := adjacent shadow aliasState
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (adjacentMarks shadow aliasState) st ∧
      (∀ k, adjacentBudget aliasState ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := adjacent_valid shadow aliasState
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (adjacent shadow aliasState))
      (file := fileWith (adjacent shadow aliasState))
      (outer := ⟨112,233⟩) (adjacent_schedule shadow aliasState) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (adjacent shadow aliasState))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Same alias and source positions as the strict comparison witness. -/
def aliasEquality (shadow : Bool) (f := "n") (last : Option String := none) : List SStmt :=
  match adjacent shadow true f last with
  | [a,c,b,.require (.mk (.binary .lt lhs rhs) root) stmt] =>
    [a,c,b,.require (.mk (.binary .eq lhs rhs) root) stmt]
  | _ => []

theorem aliasEq_gain (shadow : Bool) :
    ActionScope.beforeAliasEquality ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (aliasEquality shadow) = none := by
  cases shadow <;> rfl

theorem aliasEq_schedule (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (aliasEquality shadow) =
      some (adjacentMarks shadow true,16) := by
  cases shadow <;> rfl

theorem aliasEq_wrong (shadow : Bool) :
    let bad := aliasEquality shadow "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (adjacentMarks shadow true,16) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> exact ⟨rfl,by decide +kernel⟩

theorem aliasEq_valid (shadow : Bool) :
    ∃ src, Valid (graphWith (aliasEquality shadow)) "demo" src ∧ src.size = ⟨62,8⟩ := by
  suffices h : (bounded (graphWith (aliasEquality shadow)) "demo").map Source.size = some ⟨62,8⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> decide +kernel

theorem aliasEq_complete (shadow : Bool) :
    let ss := aliasEquality shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (adjacentMarks shadow true) st ∧
      (∀ k, 16 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := aliasEq_valid shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (aliasEquality shadow))
      (file := fileWith (aliasEquality shadow))
      (outer := ⟨112,233⟩) (aliasEq_schedule shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (aliasEquality shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

def flipAlias (shadow : Bool) (f := "n") (last : Option String := none) : List SStmt :=
  match aliasEquality shadow with
  | [a,c,b,.require (.mk (.binary .eq _ _) _) _] =>
    let x := ActionLocals.localName shadow
    let proj := Expr.mk (.field (ref (last.getD x) 163) (ident f 165)) ⟨163,166⟩
    [a,c,b,.require (.mk (.binary .eq (.mk (.int 2) ⟨158,159⟩) proj) ⟨158,166⟩) ⟨150,168⟩]
  | _ => []

/-- In chronological order the projected field precedes the deferred
literal even though its source span follows the literal. -/
def flippedMarks (shadow : Bool) : Writes :=
  let types : TypeWrites := [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),
    (⟨122,127⟩,.flag),(⟨136,140⟩,.state),(⟨163,164⟩,.state),(⟨163,166⟩,.number),
    (⟨158,159⟩,.number),(⟨158,166⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨163,164⟩,ActionLocals.localName shadow),(⟨122,123⟩,"x")]⟩

theorem flipped_gain (shadow : Bool) :
    ActionScope.beforeLiteralAlias ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (flipAlias shadow) = none := by
  cases shadow <;> rfl

theorem flipped_schedule (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (flipAlias shadow) =
      some (flippedMarks shadow,16) := by
  cases shadow <;> rfl

theorem flipped_wrong (shadow : Bool) :
    let bad := flipAlias shadow "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (flippedMarks shadow,16) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> exact ⟨rfl,by decide +kernel⟩

theorem flipped_valid (shadow : Bool) :
    ∃ src, Valid (graphWith (flipAlias shadow)) "demo" src ∧ src.size = ⟨62,8⟩ := by
  suffices h : (bounded (graphWith (flipAlias shadow)) "demo").map Source.size = some ⟨62,8⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> decide +kernel

theorem flipped_complete (shadow : Bool) :
    let ss := flipAlias shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (flippedMarks shadow) st ∧
      (∀ k, 16 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := flipped_valid shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (flipAlias shadow))
      (file := fileWith (flipAlias shadow))
      (outer := ⟨112,233⟩) (flipped_schedule shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (flipAlias shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- As in ActionTypes, shift the binder for the longer Bool control.
Keep the projection and all of its uses fixed. -/
def groupedInt (shadow : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") : List SStmt :=
  match adjacent shadow false f last with
  | [a,c,.let_ _ _ init pos,test] =>
    let lo := if annotation == "Bool" then 130 else 131
    let x := ident (ActionLocals.localName shadow) lo
    [a,c,Annotated.stmt ⟨x,x.span,x.span,init,⟨lo,pos.hi⟩⟩ (some (ty annotation (lo+1))),test]
  | _ => []

theorem groupedInt_gain (shadow : Bool) :
    ActionScope.beforeGroupedInt ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (groupedInt shadow) = none := by
  cases shadow <;> rfl

theorem groupedInt_schedule (shadow : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groupedInt shadow) =
      some (adjacentMarks shadow false,15) := by
  cases shadow <;> rfl

theorem groupedInt_wrong (shadow : Bool) :
    let bad := groupedInt shadow "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (adjacentMarks shadow false,15) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> exact ⟨rfl,by decide +kernel⟩

theorem groupedInt_valid (shadow : Bool) :
    ∃ src, Valid (graphWith (groupedInt shadow)) "demo" src ∧ src.size = ⟨65,9⟩ := by
  suffices h : (bounded (graphWith (groupedInt shadow)) "demo").map Source.size = some ⟨65,9⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> decide +kernel

theorem groupedInt_complete (shadow : Bool) :
    let ss := groupedInt shadow
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (adjacentMarks shadow false) st ∧
      (∀ k, 15 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := groupedInt_valid shadow
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (groupedInt shadow))
      (file := fileWith (groupedInt shadow))
      (outer := ⟨112,233⟩) (groupedInt_schedule shadow) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (groupedInt shadow))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

def doubleGroup (shadow annotated : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") : List SStmt :=
  match groupedInt shadow f last annotation with
  | [a,c,.let_ p ann _ _,test] =>
    let inner := Expr.mk (.block (.mk [] (.mk .selfValue ⟨137,141⟩) ⟨136,142⟩)) ⟨136,142⟩
    let outer := Expr.mk (.block (.mk [] inner ⟨135,143⟩)) ⟨135,143⟩
    let value := Expr.mk (.field outer (ident f 144)) ⟨135,145⟩
    let lo := if annotation == "Bool" then 130 else 131
    [a,c,.let_ p (if annotated then ann else none) value ⟨lo,145⟩,test]
  | _ => []

def doubleMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨137,141⟩,.state),(⟨136,142⟩,.state),(⟨135,143⟩,.state),(⟨135,145⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨122,123⟩,"x")]⟩

theorem doubleGroup_gain (shadow annotated : Bool) :
    ActionScope.beforeWrapped ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (doubleGroup shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem doubleGroup_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (doubleGroup shadow annotated) =
      some (doubleMarks shadow,17) := by
  cases shadow <;> cases annotated <;> rfl

theorem doubleGroup_wrong (shadow annotated : Bool) :
    let bad := doubleGroup shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (doubleMarks shadow,17) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem doubleGroup_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (doubleGroup shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 67 else 66,11⟩ := by
  suffices h : (bounded (graphWith (doubleGroup shadow annotated)) "demo").map Source.size = some ⟨if annotated then 67 else 66,11⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem doubleGroup_complete (shadow annotated : Bool) :
    let ss := doubleGroup shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (doubleMarks shadow) st ∧
      (∀ k, 17 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := doubleGroup_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (doubleGroup shadow annotated))
      (file := fileWith (doubleGroup shadow annotated))
      (outer := ⟨112,233⟩) (doubleGroup_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (doubleGroup shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

def letGroup (shadow annotated : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") : List SStmt :=
  match groupedInt shadow f last annotation with
  | [a,c,.let_ p ann _ _,test] =>
    let b := ActionLocals.binding "t" 136 (.mk (.int 1) ⟨137,138⟩)
    let recv := Expr.mk (.block (.mk [b] (.mk .selfValue ⟨139,143⟩) ⟨135,144⟩)) ⟨135,144⟩
    let value := Expr.mk (.field recv (ident f 145)) ⟨135,146⟩
    let lo := if annotation == "Bool" then 130 else 131
    [a,c,.let_ p (if annotated then ann else none) value ⟨lo,146⟩,test]
  | _ => []

def letMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨137,138⟩,.number),(⟨139,143⟩,.state),(⟨135,144⟩,.state),(⟨135,146⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨122,123⟩,"x")]⟩

theorem letGroup_gain (shadow annotated : Bool) :
    ActionScope.beforeLocals ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (letGroup shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem letGroup_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (letGroup shadow annotated) =
      some (letMarks shadow,17) := by
  cases shadow <;> cases annotated <;> rfl

theorem letGroup_wrong (shadow annotated : Bool) :
    let bad := letGroup shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (letMarks shadow,17) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem letGroup_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (letGroup shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 68 else 67,10⟩ := by
  suffices h : (bounded (graphWith (letGroup shadow annotated)) "demo").map Source.size = some ⟨if annotated then 68 else 67,10⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem letGroup_complete (shadow annotated : Bool) :
    let ss := letGroup shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (letMarks shadow) st ∧
      (∀ k, 17 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := letGroup_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (letGroup shadow annotated))
      (file := fileWith (letGroup shadow annotated))
      (outer := ⟨112,233⟩) (letGroup_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (letGroup shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- An annotated x shadows the action local only inside the receiver.
The initializer of t must read this inner x before the scope is popped. -/
def copyGroup (shadow annotated : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") (useName := "x") : List SStmt :=
  match letGroup shadow annotated f last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let x := ident "x" 136
    let lit := Expr.mk (.int 5) ⟨141,142⟩
    let b := Annotated.stmt ⟨x,x.span,x.span,lit,⟨136,142⟩⟩ (some (ty annotation 137))
    let q := ActionLocals.binding "t" 143 (ref useName 144)
    let recv := Expr.mk (.block (.mk [b,q] (.mk .selfValue ⟨146,150⟩) ⟨135,151⟩)) ⟨135,151⟩
    let value := Expr.mk (.field recv (ident f 152)) ⟨135,153⟩
    [a,c,.let_ p ann value ⟨131,153⟩,.require test ⟨156,166⟩]
  | _ => []

def copyGroupMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨141,142⟩,.number),(⟨144,145⟩,.number),(⟨146,150⟩,.state),(⟨135,151⟩,.state),(⟨135,153⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨144,145⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem copyGroup_gain (shadow annotated : Bool) :
    ActionScope.beforeCopies ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (copyGroup shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem copyGroup_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (copyGroup shadow annotated) =
      some (copyGroupMarks shadow,19) := by
  cases shadow <;> cases annotated <;> rfl

theorem copyGroup_wrong (shadow annotated : Bool) :
    let bad := copyGroup shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (copyGroupMarks shadow,19) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem copyGroup_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (copyGroup shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 72 else 71,10⟩ := by
  suffices h : (bounded (graphWith (copyGroup shadow annotated)) "demo").map Source.size = some ⟨if annotated then 72 else 71,10⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem copyGroup_complete (shadow annotated : Bool) :
    let ss := copyGroup shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (copyGroupMarks shadow) st ∧
      (∀ k, 19 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := copyGroup_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (copyGroup shadow annotated))
      (file := fileWith (copyGroup shadow annotated))
      (outer := ⟨112,233⟩) (copyGroup_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (copyGroup shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The inner initializer observes x through the empty block. Its
resolution and the block type are recorded before the receiver. -/
def groupedCopy (shadow annotated : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") (useName := "x") : List SStmt :=
  match letGroup shadow annotated f last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let x := ident "x" 136
    let lit := Expr.mk (.int 5) ⟨141,142⟩
    let b := Annotated.stmt ⟨x,x.span,x.span,lit,⟨136,142⟩⟩ (some (ty annotation 137))
    let grouped := Expr.mk (.block (.mk [] (ref useName 145) ⟨144,147⟩)) ⟨144,147⟩
    let q := ActionLocals.binding "t" 143 grouped
    let recv := Expr.mk (.block (.mk [b,q] (.mk .selfValue ⟨148,152⟩) ⟨135,153⟩)) ⟨135,153⟩
    let value := Expr.mk (.field recv (ident f 154)) ⟨135,155⟩
    [a,c,.let_ p ann value ⟨131,155⟩,.require test ⟨156,166⟩]
  | _ => []

def groupedCopyMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨141,142⟩,.number),(⟨145,146⟩,.number),(⟨144,147⟩,.number),(⟨148,152⟩,.state),(⟨135,153⟩,.state),(⟨135,155⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨145,146⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem groupedCopy_gain (shadow annotated : Bool) :
    ActionScope.beforeCopyGroups ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (groupedCopy shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem groupedCopy_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (groupedCopy shadow annotated) =
      some (groupedCopyMarks shadow,22) := by
  cases shadow <;> cases annotated <;> rfl

theorem groupedCopy_wrong (shadow annotated : Bool) :
    let bad := groupedCopy shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (groupedCopyMarks shadow,22) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem groupedCopy_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (groupedCopy shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 74 else 73,12⟩ := by
  suffices h : (bounded (graphWith (groupedCopy shadow annotated)) "demo").map Source.size = some ⟨if annotated then 74 else 73,12⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem groupedCopy_complete (shadow annotated : Bool) :
    let ss := groupedCopy shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (groupedCopyMarks shadow) st ∧
      (∀ k, 22 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := groupedCopy_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (groupedCopy shadow annotated))
      (file := fileWith (groupedCopy shadow annotated))
      (outer := ⟨112,233⟩) (groupedCopy_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (groupedCopy shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The grouped sum reads the inner x before binding t. The final guard
sees the action scope after the receiver's bindings have been popped. -/
def sumCopy (shadow annotated : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") (useName := "x") : List SStmt :=
  match letGroup shadow annotated f last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let x := ident "x" 136
    let lit := Expr.mk (.int 5) ⟨141,142⟩
    let b := Annotated.stmt ⟨x,x.span,x.span,lit,⟨136,142⟩⟩ (some (ty annotation 137))
    let sum := Expr.mk (.binary .add (ref useName 145) (.mk (.int 1) ⟨147,148⟩)) ⟨145,148⟩
    let grouped := Expr.mk (.block (.mk [] sum ⟨144,149⟩)) ⟨144,149⟩
    let q := ActionLocals.binding "t" 143 grouped
    let recv := Expr.mk (.block (.mk [b,q] (.mk .selfValue ⟨149,153⟩) ⟨135,154⟩)) ⟨135,154⟩
    let value := Expr.mk (.field recv (ident f 155)) ⟨135,156⟩
    [a,c,.let_ p ann value ⟨131,156⟩,.require test ⟨156,166⟩]
  | _ => []

def sumCopyMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨141,142⟩,.number),(⟨145,146⟩,.number),(⟨147,148⟩,.number),(⟨145,148⟩,.number),
     (⟨144,149⟩,.number),(⟨149,153⟩,.state),(⟨135,154⟩,.state),(⟨135,156⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨145,146⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem sumCopy_gain (shadow annotated : Bool) :
    ActionScope.beforeGroupedArithmetic ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (sumCopy shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem sumCopy_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (sumCopy shadow annotated) =
      some (sumCopyMarks shadow,25) := by
  cases shadow <;> cases annotated <;> rfl

theorem sumCopy_wrong (shadow annotated : Bool) :
    let bad := sumCopy shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (sumCopyMarks shadow,25) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem sumCopy_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (sumCopy shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 76 else 75,13⟩ := by
  suffices h : (bounded (graphWith (sumCopy shadow annotated)) "demo").map Source.size = some ⟨if annotated then 76 else 75,13⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem sumCopy_complete (shadow annotated : Bool) :
    let ss := sumCopy shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (sumCopyMarks shadow) st ∧
      (∀ k, 25 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := sumCopy_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (sumCopy shadow annotated))
      (file := fileWith (sumCopy shadow annotated))
      (outer := ⟨112,233⟩) (sumCopy_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (sumCopy shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Keep the spans of sumCopy while removing just the empty block.
The sum has a type entry of its own and no enclosing group entry. -/
def bareSum (shadow annotated : Bool) (f := "n") (last : Option String := none)
    (annotation := "Int") (useName := "x") : List SStmt :=
  match letGroup shadow annotated f last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let x := ident "x" 136
    let lit := Expr.mk (.int 5) ⟨141,142⟩
    let b := Annotated.stmt ⟨x,x.span,x.span,lit,⟨136,142⟩⟩ (some (ty annotation 137))
    let sum := Expr.mk (.binary .add (ref useName 145) (.mk (.int 1) ⟨147,148⟩)) ⟨145,148⟩
    let t := ident "t" 143
    let q := Annotated.stmt ⟨t,t.span,t.span,sum,⟨143,149⟩⟩ none
    let recv := Expr.mk (.block (.mk [b,q] (.mk .selfValue ⟨149,153⟩) ⟨135,154⟩)) ⟨135,154⟩
    let value := Expr.mk (.field recv (ident f 155)) ⟨135,156⟩
    [a,c,.let_ p ann value ⟨131,156⟩,.require test ⟨156,166⟩]
  | _ => []

def bareSumMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨141,142⟩,.number),(⟨145,146⟩,.number),(⟨147,148⟩,.number),(⟨145,148⟩,.number),
     (⟨149,153⟩,.state),(⟨135,154⟩,.state),(⟨135,156⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨145,146⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem bareSum_gain (shadow annotated : Bool) :
    ActionScope.beforeBareArithmetic ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (bareSum shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem bareSum_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (bareSum shadow annotated) =
      some (bareSumMarks shadow,22) := by
  cases shadow <;> cases annotated <;> rfl

theorem bareSum_wrong (shadow annotated : Bool) :
    let bad := bareSum shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = some (bareSumMarks shadow,22) ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem bareSum_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (bareSum shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 74 else 73,11⟩ := by
  suffices h : (bounded (graphWith (bareSum shadow annotated)) "demo").map Source.size = some ⟨if annotated then 74 else 73,11⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem bareSum_complete (shadow annotated : Bool) :
    let ss := bareSum shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (bareSumMarks shadow) st ∧
      (∀ k, 22 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := bareSum_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (bareSum shadow annotated))
      (file := fileWith (bareSum shadow annotated))
      (outer := ⟨112,233⟩) (bareSum_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (bareSum shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- An inner Int binder computes self.n + 1 before the outer projection.
The action suffix reads the fresh or shadowing result after scope exit. -/
def fieldSum (shadow annotated : Bool) (fieldName := "n") (last : Option String := none)
    (annotation := "Int") (outer := "n") : List SStmt :=
  match letGroup shadow annotated outer last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let t := ident "t" 136
    let field := Expr.mk (.field (.mk .selfValue ⟨140,144⟩) (ident fieldName 145)) ⟨140,146⟩
    let value := Expr.mk (.binary .add field (.mk (.int 1) ⟨147,148⟩)) ⟨140,148⟩
    let q := Annotated.stmt ⟨t,t.span,t.span,value,⟨136,148⟩⟩ (some (ty annotation 137))
    let recv := Expr.mk (.block (.mk [q] (.mk .selfValue ⟨149,153⟩) ⟨135,154⟩)) ⟨135,154⟩
    let proj := Expr.mk (.field recv (ident outer 155)) ⟨135,156⟩
    [a,c,.let_ p ann proj ⟨131,156⟩,.require test ⟨156,166⟩]
  | _ => []

def fieldSumMarks (shadow : Bool) : Writes :=
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨140,144⟩,.state),(⟨140,146⟩,.number),(⟨147,148⟩,.number),(⟨140,148⟩,.number),
     (⟨149,153⟩,.state),(⟨135,154⟩,.state),(⟨135,156⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(⟨122,123⟩,"x")]⟩

theorem fieldSum_gain (shadow annotated : Bool) :
    ActionScope.beforeFieldArithmetic ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (fieldSum shadow annotated) = none := by
  cases shadow <;> cases annotated <;> rfl

theorem fieldSum_schedule (shadow annotated : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (fieldSum shadow annotated) =
      some (fieldSumMarks shadow,23) := by
  cases shadow <;> cases annotated <;> rfl

theorem fieldSum_wrong (shadow annotated : Bool) :
    let bad := fieldSum shadow annotated "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = none ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> exact ⟨rfl,by decide +kernel⟩

theorem fieldSum_valid (shadow annotated : Bool) :
    ∃ src, Valid (graphWith (fieldSum shadow annotated)) "demo" src ∧ src.size = ⟨if annotated then 72 else 71,12⟩ := by
  suffices h : (bounded (graphWith (fieldSum shadow annotated)) "demo").map Source.size = some ⟨if annotated then 72 else 71,12⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> decide +kernel

theorem fieldSum_complete (shadow annotated : Bool) :
    let ss := fieldSum shadow annotated
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (fieldSumMarks shadow) st ∧
      (∀ k, 23 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := fieldSum_valid shadow annotated
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (fieldSum shadow annotated))
      (file := fileWith (fieldSum shadow annotated))
      (outer := ⟨112,233⟩) (fieldSum_schedule shadow annotated) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (fieldSum shadow annotated))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A flattened chain in an empty group reads the incoming x before
rebinding it. The action reads its own binding after leaving the block. -/
def fieldChain (shadow annotated sub rev : Bool) (label := "n") (name := "x")
    (last : Option String := none) (outer := "n") : List SStmt :=
  match letGroup shadow annotated outer last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let op := if sub then _root_.Surface.BinaryOp.sub else _root_.Surface.BinaryOp.add
    let x := ident "x" 136
    let b := if rev then 140 else 138
    let field := Expr.mk (.field (.mk .selfValue ⟨b,b+4⟩) (ident label (b+5))) ⟨b,b+6⟩
    let l := if rev then ref name 138 else field
    let r := if rev then field else ref name 145
    let sum := Expr.mk (.binary op l r) ⟨138,146⟩
    let rhs := Expr.mk (.binary op sum (.mk (.int 1) ⟨147,148⟩)) ⟨138,148⟩
    let value := Expr.mk (.block (.mk [] rhs ⟨137,149⟩)) ⟨137,149⟩
    let q := Annotated.stmt ⟨x,x.span,x.span,value,⟨136,149⟩⟩ none
    let recv := Expr.mk (.block (.mk [q] (.mk .selfValue ⟨149,153⟩) ⟨135,154⟩)) ⟨135,154⟩
    let proj := Expr.mk (.field recv (ident outer 155)) ⟨135,156⟩
    [a,c,.let_ p ann proj ⟨131,156⟩,.require test ⟨156,166⟩]
  | _ => []

def fieldChainMarks (shadow rev : Bool) : Writes :=
  let firstPair : TypeWrites := if rev then
      [(⟨138,139⟩,.number),(⟨140,144⟩,.state),(⟨140,146⟩,.number)]
    else [(⟨138,142⟩,.state),(⟨138,144⟩,.number),(⟨145,146⟩,.number)]
  let path : Span := if rev then ⟨138,139⟩ else ⟨145,146⟩
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag)] ++
    firstPair ++ [(⟨147,148⟩,.number),(⟨138,148⟩,.number),(⟨137,149⟩,.number),
     (⟨149,153⟩,.state),(⟨135,154⟩,.state),(⟨135,156⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(path,"x"),(⟨122,123⟩,"x")]⟩

theorem fieldChain_gain (shadow annotated sub rev : Bool) :
    ActionScope.beforeEnclosedFields ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (fieldChain shadow annotated sub rev) = none := by
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> rfl

theorem fieldChain_schedule (shadow annotated sub rev : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (fieldChain shadow annotated sub rev) =
      some (fieldChainMarks shadow rev,29) := by
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> rfl

theorem fieldChain_wrong (shadow annotated sub rev : Bool) :
    let bad := fieldChain shadow annotated sub rev "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = none ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> exact ⟨rfl,by decide +kernel⟩

theorem fieldChain_valid (shadow annotated sub rev : Bool) :
    ∃ src, Valid (graphWith (fieldChain shadow annotated sub rev)) "demo" src ∧ src.size = ⟨if annotated then 75 else 74,15⟩ := by
  suffices h : (bounded (graphWith (fieldChain shadow annotated sub rev)) "demo").map Source.size = some ⟨if annotated then 75 else 74,15⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> decide +kernel

theorem fieldChain_complete (shadow annotated sub rev : Bool) :
    let ss := fieldChain shadow annotated sub rev
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (fieldChainMarks shadow rev) st ∧
      (∀ k, 29 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := fieldChain_valid shadow annotated sub rev
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (fieldChain shadow annotated sub rev))
      (file := fileWith (fieldChain shadow annotated sub rev))
      (outer := ⟨112,233⟩) (fieldChain_schedule shadow annotated sub rev) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (fieldChain shadow annotated sub rev))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- The inner t is local to the initializer. Its tail reads the incoming
x before rebinding x. Only the outer binding survives in the action. -/
def fieldLet (shadow annotated sub rev : Bool) (label := "n") (name := "x")
    (last : Option String := none) (outer := "n") : List SStmt :=
  match letGroup shadow annotated outer last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let op := if sub then _root_.Surface.BinaryOp.sub else _root_.Surface.BinaryOp.add
    let x := ident "x" 136
    let b := if rev then 140 else 139
    let field := Expr.mk (.field (.mk .selfValue ⟨b,b+4⟩) (ident label (b+5))) ⟨b,b+6⟩
    let l := if rev then ref name 139 else field
    let r := if rev then field else ref name 145
    let sum := Expr.mk (.binary op l r) ⟨139,146⟩
    let rhs := Expr.mk (.binary op sum (.mk (.int 1) ⟨147,148⟩)) ⟨139,148⟩
    let t := ident "t" 137
    let st := Annotated.stmt ⟨t,t.span,t.span,.mk (.int 1) ⟨138,139⟩,⟨137,139⟩⟩ none
    let value := Expr.mk (.block (.mk [st] rhs ⟨137,149⟩)) ⟨137,149⟩
    let q := Annotated.stmt ⟨x,x.span,x.span,value,⟨136,149⟩⟩ none
    let recv := Expr.mk (.block (.mk [q] (.mk .selfValue ⟨149,153⟩) ⟨135,154⟩)) ⟨135,154⟩
    let proj := Expr.mk (.field recv (ident outer 155)) ⟨135,156⟩
    [a,c,.let_ p ann proj ⟨131,156⟩,.require test ⟨156,166⟩]
  | _ => []

def fieldLetMarks (shadow rev : Bool) : Writes :=
  let firstPair : TypeWrites := if rev then
      [(⟨139,140⟩,.number),(⟨140,144⟩,.state),(⟨140,146⟩,.number)]
    else [(⟨139,143⟩,.state),(⟨139,145⟩,.number),(⟨145,146⟩,.number)]
  let path : Span := if rev then ⟨139,140⟩ else ⟨145,146⟩
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag)] ++
    [(⟨138,139⟩,.number)] ++ firstPair ++ [(⟨147,148⟩,.number),(⟨139,148⟩,.number),(⟨137,149⟩,.number),
     (⟨149,153⟩,.state),(⟨135,154⟩,.state),(⟨135,156⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(path,"x"),(⟨122,123⟩,"x")]⟩

theorem fieldLet_gain (shadow annotated sub rev : Bool) :
    ActionScope.beforeNestedFields ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (fieldLet shadow annotated sub rev) = none := by
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> rfl

theorem fieldLet_schedule (shadow annotated sub rev : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (fieldLet shadow annotated sub rev) =
      some (fieldLetMarks shadow rev,32) := by
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> rfl

theorem fieldLet_wrong (shadow annotated sub rev : Bool) :
    let bad := fieldLet shadow annotated sub rev "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = none ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> exact ⟨rfl,by decide +kernel⟩

theorem fieldLet_valid (shadow annotated sub rev : Bool) :
    ∃ src, Valid (graphWith (fieldLet shadow annotated sub rev)) "demo" src ∧ src.size = ⟨if annotated then 78 else 77,15⟩ := by
  suffices h : (bounded (graphWith (fieldLet shadow annotated sub rev)) "demo").map Source.size = some ⟨if annotated then 78 else 77,15⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> cases sub <;> cases rev <;> decide +kernel

theorem fieldLet_complete (shadow annotated sub rev : Bool) :
    let ss := fieldLet shadow annotated sub rev
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (fieldLetMarks shadow rev) st ∧
      (∀ k, 32 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := fieldLet_valid shadow annotated sub rev
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (fieldLet shadow annotated sub rev))
      (file := fileWith (fieldLet shadow annotated sub rev))
      (outer := ⟨112,233⟩) (fieldLet_schedule shadow annotated sub rev) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (fieldLet shadow annotated sub rev))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A Boolean sibling precedes the integer copy. The copy reads the incoming
x and both orders of subtraction read its replacement before scope exit. -/
def fieldMixed (shadow annotated rev : Bool) (label := "n") (name := "x")
    (last : Option String := none) (outer := "n") : List SStmt :=
  match letGroup shadow annotated outer last with
  | [a,c,.let_ p ann _ _,.require test _] =>
    let t := ident "t" 137
    let arg := Expr.mk (.bool true) ⟨138,139⟩
    let first := Annotated.stmt ⟨t,t.span,t.span,arg,⟨137,139⟩⟩ none
    let fresh := ident "x" 139
    let next := Annotated.stmt ⟨fresh,fresh.span,fresh.span,ref name 140,⟨139,141⟩⟩ none
    let b := if rev then 142 else 141
    let f := Expr.mk (.field (.mk .selfValue ⟨b,b+4⟩) (ident label (b+5))) ⟨b,b+6⟩
    let l := if rev then ref "x" 141 else f
    let r := if rev then f else ref "x" 147
    let rhs := Expr.mk (.binary .sub l r) ⟨141,148⟩
    let value := Expr.mk (.block (.mk [first,next] rhs ⟨137,149⟩)) ⟨137,149⟩
    let x := ident "x" 136
    let q := Annotated.stmt ⟨x,x.span,x.span,value,⟨136,149⟩⟩ none
    let recv := Expr.mk (.block (.mk [q] (.mk .selfValue ⟨149,153⟩) ⟨135,154⟩)) ⟨135,154⟩
    let proj := Expr.mk (.field recv (ident outer 155)) ⟨135,156⟩
    [a,c,.let_ p ann proj ⟨131,156⟩,.require test ⟨156,166⟩]
  | _ => []

def fieldMixedMarks (shadow rev : Bool) : Writes :=
  let firstPair : TypeWrites := if rev then
      [(⟨141,142⟩,.number),(⟨142,146⟩,.state),(⟨142,148⟩,.number)]
    else [(⟨141,145⟩,.state),(⟨141,147⟩,.number),(⟨147,148⟩,.number)]
  let path : Span := if rev then ⟨141,142⟩ else ⟨147,148⟩
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag)] ++
    [(⟨138,139⟩,.flag),(⟨140,141⟩,.number)] ++ firstPair ++
    [(⟨141,148⟩,.number),(⟨137,149⟩,.number),
     (⟨149,153⟩,.state),(⟨135,154⟩,.state),(⟨135,156⟩,.number),
     (⟨158,159⟩,.number),(⟨162,163⟩,.number),(⟨158,163⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨158,159⟩,ActionLocals.localName shadow),(path,"x"),(⟨140,141⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem fieldMixed_gain (shadow annotated rev : Bool) :
    ActionScope.beforeMixedFields ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (fieldMixed shadow annotated rev) = none := by
  cases shadow <;> cases annotated <;> cases rev <;> rfl

theorem fieldMixed_schedule (shadow annotated rev : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (fieldMixed shadow annotated rev) =
      some (fieldMixedMarks shadow rev,32) := by
  cases shadow <;> cases annotated <;> cases rev <;> rfl

theorem fieldMixed_wrong (shadow annotated rev : Bool) :
    let bad := fieldMixed shadow annotated rev "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = none ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> cases rev <;> exact ⟨rfl,by decide +kernel⟩

theorem fieldMixed_valid (shadow annotated rev : Bool) :
    ∃ src, Valid (graphWith (fieldMixed shadow annotated rev)) "demo" src ∧ src.size = ⟨if annotated then 79 else 78,14⟩ := by
  suffices h : (bounded (graphWith (fieldMixed shadow annotated rev)) "demo").map Source.size = some ⟨if annotated then 79 else 78,14⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> cases rev <;> decide +kernel

theorem fieldMixed_complete (shadow annotated rev : Bool) :
    let ss := fieldMixed shadow annotated rev
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (fieldMixedMarks shadow rev) st ∧
      (∀ k, 32 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := fieldMixed_valid shadow annotated rev
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (fieldMixed shadow annotated rev))
      (file := fileWith (fieldMixed shadow annotated rev))
      (outer := ⟨112,233⟩) (fieldMixed_schedule shadow annotated rev) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (fieldMixed shadow annotated rev))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A receiver comparison binds a Boolean before the incoming integer is
copied and shadowed. The numeric tail exercises both subtraction orders. -/
def fieldCompare (shadow ann rev : Bool) (label := "n") (name := "x")
    (last : Option String := none) (outer := "n") (noteName := "Bool") : List SStmt :=
  match letGroup shadow ann with
  | [a,c,.let_ p note _ _,_] =>
    let t := ident "t" 137
    let f := Expr.mk (.field (.mk .selfValue ⟨142,146⟩)
      (ident label 147)) ⟨142,148⟩
    let arg := Expr.mk (.binary .lt f (.mk (.int 2) ⟨149,150⟩)) ⟨142,150⟩
    let first := Annotated.stmt ⟨t,t.span,t.span,arg,⟨137,150⟩⟩
      (some (ty noteName 138))
    let inner := ident "x" 150
    let next := Annotated.stmt ⟨inner,inner.span,inner.span,ref name 151,⟨150,152⟩⟩ none
    let member (b : Nat) := Expr.mk (.field (.mk .selfValue ⟨b,b+4⟩) (ident outer (b+5))) ⟨b,b+6⟩
    let l := if rev then ref "x" 152 else member 152
    let r := if rev then member 153 else ref "x" 158
    let rhs := Expr.mk (.binary .sub l r) ⟨152,159⟩
    let value := Expr.mk (.block (.mk [first,next] rhs ⟨137,160⟩)) ⟨137,160⟩
    let x := ident "x" 136
    let q := Annotated.stmt ⟨x,x.span,x.span,value,⟨136,160⟩⟩ none
    let recv := Expr.mk (.block (.mk [q] (.mk .selfValue ⟨160,164⟩) ⟨135,165⟩)) ⟨135,165⟩
    let proj := Expr.mk (.field recv (ident outer 166)) ⟨135,167⟩
    let cond := ActionLocals.test (last.getD (ActionLocals.localName shadow)) 169 false
    [a,c,.let_ p note proj ⟨131,167⟩,.require cond ⟨167,177⟩]
  | _ => []

def fieldCompareMarks (shadow rev : Bool) : Writes :=
  let pair : TypeWrites := if rev then
      [(⟨152,153⟩,.number),(⟨153,157⟩,.state),(⟨153,159⟩,.number)]
    else [(⟨152,156⟩,.state),(⟨152,158⟩,.number),(⟨158,159⟩,.number)]
  let path : Span := if rev then ⟨152,153⟩ else ⟨158,159⟩
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨142,146⟩,.state),(⟨142,148⟩,.number),(⟨149,150⟩,.number),(⟨142,150⟩,.flag),
     (⟨151,152⟩,.number)] ++ pair ++
    [(⟨152,159⟩,.number),(⟨137,160⟩,.number),
     (⟨160,164⟩,.state),(⟨135,165⟩,.state),(⟨135,167⟩,.number),
     (⟨169,170⟩,.number),(⟨173,174⟩,.number),(⟨169,174⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨169,170⟩,ActionLocals.localName shadow),(path,"x"),(⟨151,152⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem fieldCompare_gain (shadow annotated rev : Bool) :
    ActionScope.beforeTestedFields ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (fieldCompare shadow annotated rev) = none := by
  cases shadow <;> cases annotated <;> cases rev <;> rfl

theorem fieldCompare_schedule (shadow annotated rev : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (fieldCompare shadow annotated rev) =
      some (fieldCompareMarks shadow rev,32) := by
  cases shadow <;> cases annotated <;> cases rev <;> rfl

theorem fieldCompare_wrong (shadow annotated rev : Bool) :
    let bad := fieldCompare shadow annotated rev "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = none ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> cases rev <;> exact ⟨rfl,by decide +kernel⟩

theorem fieldCompare_valid (shadow annotated rev : Bool) :
    ∃ src, Valid (graphWith (fieldCompare shadow annotated rev)) "demo" src ∧ src.size = ⟨if annotated then 83 else 82,15⟩ := by
  suffices h : (bounded (graphWith (fieldCompare shadow annotated rev)) "demo").map Source.size = some ⟨if annotated then 83 else 82,15⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> cases rev <;> decide +kernel

theorem fieldCompare_complete (shadow annotated rev : Bool) :
    let ss := fieldCompare shadow annotated rev
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (fieldCompareMarks shadow rev) st ∧
      (∀ k, 32 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := fieldCompare_valid shadow annotated rev
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (fieldCompare shadow annotated rev))
      (file := fileWith (fieldCompare shadow annotated rev))
      (outer := ⟨112,233⟩) (fieldCompare_schedule shadow annotated rev) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (fieldCompare shadow annotated rev))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- A negated comparison infers a Boolean before the incoming integer is
copied and shadowed. The numeric tail exercises both subtraction orders. -/
def fieldNot (shadow ann rev : Bool) (label := "n") (name := "x")
    (last : Option String := none) (outer := "n") (wrongSort := false) : List SStmt :=
  match letGroup shadow ann with
  | [a,c,.let_ p note _ _,_] =>
    let t := ident "t" 137
    let f := Expr.mk (.field (.mk .selfValue ⟨142,146⟩)
      (ident label 147)) ⟨142,148⟩
    let cmp := Expr.mk (.binary .lt f (.mk (.int 2) ⟨149,150⟩)) ⟨142,150⟩
    let arg := Expr.mk (.unary .not cmp) ⟨141,150⟩
    let first := Annotated.stmt ⟨t,t.span,t.span,arg,⟨137,150⟩⟩
      (if wrongSort then some (ty "Int" 138) else none)
    let inner := ident "x" 150
    let next := Annotated.stmt ⟨inner,inner.span,inner.span,ref name 151,⟨150,152⟩⟩ none
    let member (b : Nat) := Expr.mk (.field (.mk .selfValue ⟨b,b+4⟩) (ident outer (b+5))) ⟨b,b+6⟩
    let l := if rev then ref "x" 152 else member 152
    let r := if rev then member 153 else ref "x" 158
    let rhs := Expr.mk (.binary .sub l r) ⟨152,159⟩
    let value := Expr.mk (.block (.mk [first,next] rhs ⟨137,160⟩)) ⟨137,160⟩
    let x := ident "x" 136
    let q := Annotated.stmt ⟨x,x.span,x.span,value,⟨136,160⟩⟩ none
    let recv := Expr.mk (.block (.mk [q] (.mk .selfValue ⟨160,164⟩) ⟨135,165⟩)) ⟨135,165⟩
    let proj := Expr.mk (.field recv (ident outer 166)) ⟨135,167⟩
    let cond := ActionLocals.test (last.getD (ActionLocals.localName shadow)) 169 false
    [a,c,.let_ p note proj ⟨131,167⟩,.require cond ⟨167,177⟩]
  | _ => []

def fieldNotMarks (shadow rev : Bool) : Writes :=
  let pair : TypeWrites := if rev then
      [(⟨152,153⟩,.number),(⟨153,157⟩,.state),(⟨153,159⟩,.number)]
    else [(⟨152,156⟩,.state),(⟨152,158⟩,.number),(⟨158,159⟩,.number)]
  let path : Span := if rev then ⟨152,153⟩ else ⟨158,159⟩
  let types : TypeWrites :=
    [(⟨118,119⟩,.number),(⟨122,123⟩,.number),(⟨126,127⟩,.number),(⟨122,127⟩,.flag),
     (⟨142,146⟩,.state),(⟨142,148⟩,.number),(⟨149,150⟩,.number),(⟨142,150⟩,.flag),(⟨141,150⟩,.flag),
     (⟨151,152⟩,.number)] ++ pair ++
    [(⟨152,159⟩,.number),(⟨137,160⟩,.number),
     (⟨160,164⟩,.state),(⟨135,165⟩,.state),(⟨135,167⟩,.number),
     (⟨169,170⟩,.number),(⟨173,174⟩,.number),(⟨169,174⟩,.flag),(⟨180,184⟩,.state)]
  ⟨types.reverse,[(⟨169,170⟩,ActionLocals.localName shadow),(path,"x"),(⟨151,152⟩,"x"),(⟨122,123⟩,"x")]⟩

theorem fieldNot_gain (shadow annotated rev : Bool) :
    ActionScope.beforeNegatedFields ActionScope.initializer ⟨180,184⟩ DualTail.empty
      (fieldNot shadow annotated rev) = none := by
  cases shadow <;> cases annotated <;> cases rev <;> rfl

theorem fieldNot_schedule (shadow annotated rev : Bool) :
    ActionScope.analyze ⟨180,184⟩ DualTail.empty (fieldNot shadow annotated rev) =
      some (fieldNotMarks shadow rev,32) := by
  cases shadow <;> cases annotated <;> cases rev <;> rfl

theorem fieldNot_wrong (shadow annotated rev : Bool) :
    let bad := fieldNot shadow annotated rev "z"
    ActionScope.analyze ⟨180,184⟩ DualTail.empty bad = none ∧
      (read (graphWith bad) "demo").isNone := by
  cases shadow <;> cases annotated <;> cases rev <;> exact ⟨rfl,by decide +kernel⟩

theorem fieldNot_valid (shadow annotated rev : Bool) :
    ∃ src, Valid (graphWith (fieldNot shadow annotated rev)) "demo" src ∧ src.size = ⟨if annotated then 83 else 82,16⟩ := by
  suffices h : (bounded (graphWith (fieldNot shadow annotated rev)) "demo").map Source.size = some ⟨if annotated then 83 else 82,16⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases shadow <;> cases annotated <;> cases rev <;> decide +kernel

theorem fieldNot_complete (shadow annotated rev : Bool) :
    let ss := fieldNot shadow annotated rev
    let g := graphWith ss
    ∃ src st t, Valid g "demo" src ∧ Front.run g "demo" = .ok st ∧
      trFull st = .ok t ∧ accept g "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepWith ss) (fieldNotMarks shadow rev) st ∧
      (∀ k, 32 ≤ k → ∃ u, atFuel (stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := fieldNot_valid shadow annotated rev
  obtain ⟨_,st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    ActionScope.complete (h := stepWith (fieldNot shadow annotated rev))
      (file := fileWith (fieldNot shadow annotated rev))
      (outer := ⟨112,233⟩) (fieldNot_schedule shadow annotated rev) v rfl (.tail _ (.head _)) rfl rfl
      (GuardSequence.other_headers (fieldNot shadow annotated rev))
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

/-- Both existing regression families inhabit the source grammar.
The incoming integer is still visible to the copy after binding t. -/
theorem siblingSyntax (shadow annotated rev neg : Bool) :
    ActionScope.FieldSequence DualTail.empty
      (if neg then fieldNot shadow annotated rev else fieldCompare shadow annotated rev) := by
  let cmp : FieldLt := ⟨⟨142,146⟩,ident "n" 147,⟨142,148⟩,2,⟨149,150⟩,⟨142,150⟩⟩
  have safe : ActionLocals.localName shadow ≠ "self" := by cases shadow <;> decide
  cases neg <;>
    refine .seed (ident "x" 114) _ _ 1 _ _ (by decide) (.explicit _ _ _) ?_ <;>
    refine .requireStep _ _ (.inl rfl) (.atom (.numRef _ _ _ (by decide) (by decide)))
      (.atom (.int _ _)) ?_ <;>
    refine .project (n := 6) (ident (ActionLocals.localName shadow) 131) _ _ _ _ _ (ident "n" 166)
      _ _ ⟨ident "x" 136,_,_,_,_⟩ safe ?_ (by change "x" ≠ "self"; decide) .inferred ?_ ?_
  all_goals
    first
    | solve
      | cases annotated
        · exact .inferred
        · exact .explicit _ _ _
    | solve
      | refine .requireStep _ _ (.inl rfl) (.atom (.numRef _ _ _ ?_ ?_)) (.atom (.int _ _)) .done
        all_goals cases shadow <;> decide
    | refine .mk (v := 4) ⟨ident "t" 137,_,_,_,_⟩ _ _ (by decide) (.explicit _ _ _)
        (.direct cmp false rfl (.inl rfl)) ?_ ?_
    | refine .mk (v := 4) ⟨ident "t" 137,_,_,_,_⟩ _ _ (by decide) .inferred
        (.neg cmp false ⟨141,150⟩ rfl (.inl rfl)) ?_ ?_
  all_goals
    first
    | decide
    | refine .bind (m := 3) ⟨ident "x" 150,_,_,_,_⟩ (by decide) .inferred (.number (.path (by decide))) ?_
      cases rev <;> first
        | refine .done (.pair (.inr rfl) (.field ?_) (.path ?_))
        | refine .done (.pair (.inr rfl) (.path ?_) (.field ?_))
      all_goals first | rfl | decide

end Pipeline.Surface.Tr.Fragment.Witness.ActionField
