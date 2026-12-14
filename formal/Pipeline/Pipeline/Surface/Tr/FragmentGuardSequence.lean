import Pipeline.Surface.Tr.FragmentReceiverConjunction

/-! # Experimental F0019 / #248, sequences of mixed conjunction guards -/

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
  refine ⟨by omega,?_⟩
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
        LocalGuards.advanceScoped has act shape (fun loc => (seq.visit inputs small placed loc has).1)
          (fun loc slots scope => (seq.visit inputs small placed loc has).2.1 slots scope)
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
  have run : ∀ k, b ≤ k → ∃ u, atFuel h last (.require e q :: ss) sp k = .ok u := by
    obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
    cases name.symm.trans owner
    obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
    intro k room
    exact (seq.visit inputs small placed loc has).2.2 scope r.plain scalar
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
