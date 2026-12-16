import Pipeline.Surface.Tr.FragmentReceiverWitness

/-! # Experimental F0019 / #248, scoped and receiver leaves in a single Boolean chain -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverConjunction
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open BoolTail.ByLookup (DirectIf FlatIf conjunctionIf)
open DualTail (empty)
open CompareGuards (view atFuel)
open Scope (Seen)
open LocalGuards (Recorded)

/-- Independent syntax and two recording schedules. Only the left spine
of a conjunction loses its internal conjunction writes. A grouped leaf
may read the receiver, but cannot inherit locals from a sibling block. -/
inductive GuardTree : SExpr → Writes → Writes → Nat → Prop where
  | localFormula {e w f n d} (tree : Annotated.Formula empty e w f n d) (small : d ≤ 16) :
      GuardTree e w f n
  | grouped {e ps qs n} (tree : GroupedFormula e ps qs [] n) (small : n ≤ 16) :
      GuardTree e ⟨ps,[]⟩ ⟨qs,[]⟩ n
  | conj {l r u v lf rf a b} (sp : Span) (left : GuardTree l u lf a) (right : GuardTree r v rf b) :
      GuardTree (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b+1)

  /-- Bind a mixed guard before scanning a local suffix. The initializer
  sees the incoming environment. Its own blocks cannot export locals. -/
  | binding (b : Sequential.Binding) {ann ss e u f n a : _} (body sp : Span)
      (ok : Annotated.agrees .flag ann) (init : GuardTree b.value u f n)
      (tail : Annotated.scan (Annotated.typedPick 16)
        (DualTail.push empty b.binder.text .flag) ss e = some (.flag,a)) :
      GuardTree (.mk (.block (.mk (Annotated.stmt b ann :: ss) e body)) sp)
        ((u.thenWrite a.marks).mark sp .flag) ((u.thenWrite a.marks).mark sp .flag)
        (max n a.height + 1)

variable {s : Schema} {h : Header} {e : SExpr} {w f : Writes} {n id : Nat}
  {p q sp : Span} {st : St}

/-- Scanner soundness is uniform in schema and header. Neither is an
input of the scan or a premise of its resulting binding derivation. -/
theorem suffix_chain {ρ ss e a} (run : Annotated.scan (Annotated.typedPick 16) ρ ss e =
    some (.flag,a)) : Annotated.Chain .flag ρ ss e a :=
  Annotated.scan_sound (Annotated.typedPick_sound ⟨"S",[],[("n",.int)]⟩
    (Witness.Compare.stepWith []) 16) run

theorem GuardTree.ranges (tree : GuardTree e w f n) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | localFormula t => exact t.ranges loc
  | grouped t =>
    obtain ⟨a,b⟩ := group_positions t loc
    exact ⟨⟨a,by simp [LocalRange]⟩,⟨b,by simp [LocalRange]⟩⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

  | binding b _ _ _ _ tail ih =>
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    obtain ⟨l,_,sub',sep,r⟩ := Annotated.location (b := b) inside
    have a := (ih l).1.concat ((suffix_chain tail).range r) (within l) sub' sep
    have fit := And.intro (Mixed.enclose (mark := .flag) a.1 sub (.inr lt)) (widen a sub).2
    exact ⟨fit,fit⟩

private theorem children {l r} (input : Input s h (.mk (.binary .and l r) sp)) :
    Input s h l ∧ Input s h r := by
  obtain ⟨a,b,c,d,_,_,_,hit⟩ := input
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨_,_,_,_,left,right,_⟩ := Operands.sizes_of hit
    exact ⟨⟨a,b,c,d,_,_,_,left⟩,⟨a,b,c,d,_,_,_,right⟩⟩

private theorem initial_input {ann ss e body} (b : Sequential.Binding)
    (input : Input s h (.mk (.block (.mk (Annotated.stmt b ann :: ss) e body)) sp)) :
    Input s h b.value := by
  obtain ⟨a,b',c,d,act,w,t,hit⟩ := input
  cases d with
  | zero => contradiction
  | succ d =>
    unfold Mixed.infer at hit
    rw [expr] at hit
    obtain ⟨_,body,_⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Fragment.block,Annotated.stmt,List.forIn_cons,pure,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at body
    obtain ⟨_,⟨_,⟨_,_,_,_,i,init,_,_,rfl⟩,_⟩,_,_,rfl⟩ := body
    exact ⟨a,b',c,d,false,_,_,init⟩

open IntLet (inScope under write_under)

theorem GuardTree.runs (tree : GuardTree e w f n) (input : Input s (view h) e) (loc : Syntax.Located p e) :
    DirectIf PlainScope s (view h) (Fusion.access h empty) e w n ∧
      FlatIf PlainScope s (view h) (Fusion.access h empty) e f n := by
  induction tree generalizing p with
  | localFormula t small => exact t.runs small loc
  | grouped t small =>
    obtain ⟨direct,flat⟩ := group_runs t small loc input
    exact ⟨fun slots _ room => direct ⟨slots.1,by simp⟩ room,
      fun slots _ room => flat ⟨slots.1,by simp⟩ room⟩
  | conj span _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    obtain ⟨a,b⟩ := children input
    exact conjunctionIf Annotated.scope_write span (il a l).2 (ir b r).1

  | @binding b ann ss e u f n a body sp ok _ tail ih =>
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    obtain ⟨l,_,_,_,r⟩ := Annotated.location (b := b) inside
    have head := ih (initial_input b input) l
    apply BoolTail.ByLookup.stopIf (by intro rest; rw [chain.go.eq_def] <;> rfl)
    intro st id fuel want slots plain room ctx
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
    obtain ⟨here,fresh⟩ := slots.mark
    have inner : Lookup.Slots (Fusion.access h empty) s (view h) id (inScope [] st)
        (u.thenWrite a.marks) :=
      ⟨under fresh.1 [],fun _ _ => ⟨by simp [LinkTail.access,empty],by simp [empty],
        fun _ bad => by contradiction⟩⟩
    obtain ⟨before,after⟩ := inner.seq
    have arg : (ann.map fun _ => Check.Ty.bool) = none ∨
        (ann.map fun _ => Check.Ty.bool) = some .bool := by cases ann <;> simp
    have run := (head.1 before ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩
      (d := j) (by omega) arg).1
    rw [write_under] at run after
    have ready : Ready s (view h) id st (a.marks.types ++ u.types) := fresh.1
    obtain ⟨out,rest⟩ := (suffix_chain tail).visit (h := h) r
      (sc := [(b.binder.text,.bool,.none)]) (fun x m => Sorted.push_access (after.2 x m))
      (Annotated.scope_write plain _ _ _ _) ((ready.locals u.names).append.2) (d := j) (by omega) ctx
    have full := Annotated.visit_cons b plain ok run rest
    apply fresh_bool_step here (by simp [Expr.k]) ctx
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    rw [← write_append] at full
    simp only [Expr.k]
    exact Nested.pop full

theorem GuardTree.render (tree : GuardTree e w f n) (input : Input s (view h) e)
    (scope : PlainScope st) (loc : Syntax.Located p e) (has : h.2.selfParam.isSome = true)
    (plain : NamedLt.Plain st) (scalar : Scalar s id st)
    (safe : ∀ q, Syntax.Inside p q → bvAt (NamedLt.bound h st) q = none)
    (seen : Seen id (NamedLt.bound h st) w ∨ Seen id (NamedLt.bound h st) f)
    (fuel : Nat) (room : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr fuel .empty (Model.selfTy .int) (NamedLt.bound h st) e = .ok ⟨.bool,t⟩ := by
  have ctx := CompareGuards.context has st
  have state : (NamedLt.bound h st).st = st := (Witness.Action.context_frame true h st).1
  have no : NamedLt.Plain (NamedLt.bound h st).st := by rw [state]; exact plain
  induction tree generalizing fuel with
  | localFormula t =>
    have visible := Scope.origin (view h) st
    rw [ctx] at visible
    have env : DualTail.Env h empty (Model.selfTy .int) (NamedLt.bound h st) :=
      ⟨visible,by simp [empty]⟩
    exact t.translate env (state.symm ▸ scope) (Witness.Action.context_frame true h st).2
      no (by rw [state]; exact scalar) loc safe seen fuel room
  | grouped t =>
    have run := group_translate t plain scalar input loc (by rw [ctx]; exact safe)
      (by rw [ctx]; exact seen.imp (·.1) (·.1)) (by simp [Names]) fuel room
    rw [ctx] at run
    exact run
  | @conj l r _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨left,right⟩ := operands loc
    obtain ⟨a,b⟩ := children input
    obtain ⟨sl,sr⟩ := (seen.elim (fun r => r.tail) (fun r => r)).seq
    obtain ⟨x,lhs⟩ := il a left (.inr sl) d (by omega)
    obtain ⟨y,rhs⟩ := ir b right (.inl sr) d (by omega)
    refine ⟨Tm.and x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Model.selfTy .int) (NamedLt.bound h st) .and l r = _
    rw [trBinary]
    simp only [safe _ (within left),safe _ (within right),BoolTail.atBool lhs,BoolTail.atBool rhs]
    rfl

  | @binding b ann ss e u f n a body sp ok _ tail ih =>
    have visible := Scope.origin (view h) st
    rw [ctx] at visible
    have env : DualTail.Env h empty (Model.selfTy .int) (NamedLt.bound h st) :=
      ⟨visible,by simp [empty]⟩
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    obtain ⟨l,_,sub',_,r⟩ := Annotated.location (b := b) inside
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    have part := loc.span.trans sub
    obtain ⟨sl,sr⟩ := (or_self_iff.mp seen).tail.seq
    obtain ⟨x,run⟩ := ih (initial_input b input) (raiseLoc part l) (.inl sl) d (by omega)
    have scp : PlainScope (NamedLt.bound h st).st := state.symm ▸ scope
    have unit := (Witness.Action.context_frame true h st).2
    obtain ⟨y,rest⟩ := (suffix_chain tail).translate (env.push b.binder.text .flag) scp unit no
      (show Scalar s id (NamedLt.bound h st).st by rw [state]; exact scalar) (part.trans sub') r safe sr (d+1) (by omega)
    simp only [DualTail.target] at rest
    refine ⟨Tm.letIn ((NamedLt.bound h st).name b.binder.text) x y,?_⟩
    rw [tr,no.want]
    change trBlock (d+2) .empty (Model.selfTy .int) (NamedLt.bound h st)
      (Annotated.stmt b ann :: ss) e = _
    rw [trBlock.eq_def]
    simp only [Annotated.stmt,Annotated.let_value scp unit ok,run,Bind.bind,Except.bind,rest]
    rfl

open Syntax (Suffix SuffixAt Inside)

theorem GuardTree.consume {c ty outer tail ss} (tree : GuardTree c w f n) (input : Input s (view h) c)
    (small : n ≤ 256) (scope : PlainScope st) (loc : Syntax.Located p c)
    (ready : Ready s h id st w.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) tail outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss tail outer) ty).run
        (write id (headerKey h) st w.types w.names) := by
  have shifted : Ready s (view h) id st w.types := by
    refine ⟨ready.scalar,?_,ready.distinct,?_⟩
    · rw [CompareGuards.key]
      exact fun _ => ready.self has
    · rw [CompareGuards.key]
      exact ready.fresh
  have slots : Lookup.Slots (Fusion.access h empty) s (view h) id (inScope [] st) w :=
    ⟨under shifted [],fun _ _ => ⟨by simp [LinkTail.access,empty],by simp [empty],
      fun _ bad => by contradiction⟩⟩
  have visit := ((tree.runs input loc).1 slots ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩
    (want := some .bool) (d := 99995) (by omega) (.inr rfl)).1
  rw [CompareGuards.key,write_under] at visit
  have step : (stepStmtAt (99998+1) (.require c q)).run (inScope [] st) =
      .ok ((),inScope [] (write id (headerKey h) st w.types w.names)) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,visit]
    rfl
  unfold inScope at step
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  rw [show checkDepth = 99998 + 2 from rfl]
  simp only [stepBlockAt,arm_scope,List.forIn_cons,StateT.run_bind,step,ok_bind,
    StateT.run_pure,pure_bind]

def result (w : Writes) (sp : Span) := w.thenWrite ⟨[(sp,.state)],[]⟩

/-- One require followed by the state tail. Checking threads the tables
forward, while rendering reads both parts from the same final state. -/
theorem GuardTree.visit (tree : GuardTree e w f n) (input : Input s (view h) e)
    (loc : Suffix p [.require e q] (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (small : n ≤ 256) :
    Fits p (result w sp) ∧
    (∀ {st id outer}, Ready s h id st (result w sp).types → PlainScope st →
      (Check.stepBlock (.mk [.require e q] (.mk .selfValue sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st (result w sp).types (result w sp).names)) ∧
    (∀ {last id k}, PlainScope last → NamedLt.Plain last → Scalar s id last →
      (∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none) →
      Seen id (NamedLt.bound h last) (result w sp) → max (3*n+2) 5 ≤ k →
      ∃ t, atFuel h last [.require e q] sp k = .ok t) := by
  cases e
  obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
  have base : Annotated.Plan sp [] ⟨[(sp,.state)],[]⟩ := .done
  have fit := base.range (s := s) (h := h) later
  refine ⟨(tree.ranges here).1.concat fit here.span sub sep,?_,?_⟩
  · intro st id outer slots scope
    have fresh : Ready s h id st ([(sp,.state)] ++ w.types) := slots
    have run := base.run (outer := outer) later (Annotated.scope_write scope id (headerKey h)
      w.types w.names) has ((fresh.locals w.names).append.2) (by decide)
    unfold Check.stepBlock at run ⊢
    rw [tree.consume input small scope here fresh.append.1 has,run]
    simp only [result,Writes.thenWrite,write_append]
  · intro last id k scope plain scalar safe seen room
    obtain ⟨d,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    unfold result at seen
    obtain ⟨x,guardTerm⟩ := tree.render input scope here has plain scalar safe
      (.inl seen.seq.1) d (by omega)
    obtain ⟨y,suffix⟩ := base.render later scope has plain scalar (fun q i => safe q (sub.trans i))
      seen.seq.2 (k := d+1) (by change 4 ≤ d+1; omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold atFuel at suffix ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTree.atBool guardTerm,suffix]
    rfl

open Variant Inventory TypedChain
variable {g : Graph} {m : String} {src : Source} {file : SourceFile} {outer : Span}

private theorem derive (v : Valid g m src) (hf : g.files = [file])
    (mem : h ∈ file.ast.items.flatMap headers)
    (shape : h.2.body = .mk [.require e q] (.mk .selfValue sp) outer) :
    h.2.selfParam.isSome = true ∧ Input src.layout (view h) e := by
  have pos := (header_ranges v.2.1 hf).1 h mem
  obtain ⟨has,_,run⟩ := CompareGuards.scan pos ((signature_inputs v hf).typed h mem)
    (body_inputs v hf h mem) (Sequential.budgets v hf h mem) shape
    (fun xs => xs = [] ∨ xs = [.require e q])
    (fun xs => xs = [.require e q] → Input src.layout (view h) e)
    (fun _ => 0) (.inr rfl) rfl (by simp)
    (by rintro _ _ (bad | eq); contradiction; cases eq; exact ⟨_,_,rfl,.inl rfl⟩)
    (by
      intro c q' tail v _ sig val _
      refine ⟨Nat.zero_le _,?_⟩
      intro eq
      cases eq
      exact ⟨pos.guardSignature,sig,rfl,16,false,some .bool,v,val⟩)
  exact ⟨has,run rfl⟩

/-- One new action in an otherwise previously covered file. Both the
inferred input and the final-state reads are derived from source validity. -/
theorem GuardTree.complete (tree : GuardTree e w f n) (small : n ≤ 256)
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (act : h.2.kind = .action)
    (shape : h.2.body = .mk [.require e q] (.mk .selfValue sp) outer)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h) :
    ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      Recorded src.layout h (result w sp) last ∧
      (∀ k, max (3*n+2) 5 ≤ k → ∃ u, atFuel h last [.require e q] sp k = .ok u) ∧
      stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true =
        atFuel h last [.require e q] sp 1000 := by
  have active := Guarded.outside act shape
  obtain ⟨has,input⟩ := derive v hf mem shape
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
    (j = h → Recorded src.layout h (result w sp) last)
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
      have next : Advance src.layout h (After h (Recorded src.layout h (result w sp))) :=
        LocalGuards.advanceScoped has act shape (fun loc => (tree.visit input loc has small).1)
          (fun loc slots scope => (tree.visit input loc has small).2.1 slots scope)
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
  have run : ∀ k, max (3*n+2) 5 ≤ k → ∃ u, atFuel h last [.require e q] sp k = .ok u := by
    obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
    cases name.symm.trans owner
    obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
    intro k room
    exact (tree.visit input loc has small).2.2 scope r.plain scalar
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

namespace Pipeline.Surface.Tr.Fragment.Witness.ReceiverConjunction
open _root_.Surface LocalTail
open Fragment.ReceiverConjunction (GuardTree result)
open Compare (graphWith fileWith stepWith)
open ReceiverGuard (projection)
open LocalGuards (Recorded)
open CompareGuards (atFuel)

def localBlock (i : Nat) : SExpr :=
  let b := NestedAnn.bind "x" "Bool" (i+1) (i+11) (.mk (.bool true) ⟨i+7,i+11⟩)
  .mk (.block (.mk [b] (ref "x" (i+13)) ⟨i,i+19⟩)) ⟨i,i+19⟩

def test (i : Nat) (rev : Bool) (name : String) : SExpr :=
  let pair := if rev then (Expr.mk (.int 2) ⟨i,i+1⟩,projection name (i+5))
    else (projection name i,Expr.mk (.int 2) ⟨i+10,i+11⟩)
  .mk (.binary .lt pair.1 pair.2) ⟨i,i+11⟩

def condition (swap rev : Bool) (name : String) : SExpr :=
  let l := if swap then test 120 rev name else localBlock 120
  let r := if swap then localBlock 150 else test 150 rev name
  let first := Expr.mk (.binary .and l (.mk (.bool true) ⟨141,145⟩)) ⟨120,145⟩
  .mk (.binary .and first r) ⟨120,170⟩

def guards (swap rev : Bool) (name := "n") : List SStmt :=
  [.require (condition swap rev name) ⟨116,171⟩]

def graph (swap rev : Bool) := graphWith (guards swap rev)

theorem original (rev : Bool) (name : String) :
    guards false rev name = RootFlag.pair (ReceiverGuard.comparison rev name) := by
  cases rev <;> rfl

def blockMarks (i : Nat) : Writes :=
  ⟨[(⟨i,i+19⟩,.flag),(⟨i+13,i+14⟩,.flag),(⟨i+7,i+11⟩,.flag)],[(⟨i+13,i+14⟩,"x")]⟩

def testMarks (i : Nat) (rev : Bool) : Writes :=
  let pair : TypeWrites := if rev then
    [(⟨i,i+1⟩,.number),(⟨i+5,i+11⟩,.number),(⟨i+5,i+9⟩,.state)] else
    [(⟨i+10,i+11⟩,.number),(⟨i,i+6⟩,.number),(⟨i,i+4⟩,.state)]
  ⟨(⟨i,i+11⟩,.flag) :: pair,[]⟩

/-- Reverse execution order. The outer root is present, 120..145 is
absent, and the receiver is checked before the literal in both orders. -/
def flat (swap rev : Bool) : Writes :=
  let l := if swap then testMarks 120 rev else blockMarks 120
  let r := if swap then blockMarks 150 else testMarks 150 rev
  ⟨r.types ++ ((⟨141,145⟩,.flag) :: l.types),r.names ++ l.names⟩

def marks (swap rev : Bool) := (flat swap rev).mark ⟨120,170⟩ .flag

theorem localTree (i : Nat) : GuardTree (localBlock i) (blockMarks i) (blockMarks i) 3 := by
  let a : Series.Info :=
    ⟨⟨[(⟨i+13,i+14⟩,.flag),(⟨i+7,i+11⟩,.flag)],[(⟨i+13,i+14⟩,"x")]⟩,⟨[],[]⟩,2⟩
  refine .localFormula (.block (a := a) _ _ ?_) (by decide)
  exact Annotated.scan_sound (Annotated.leaf_sound ⟨"S",[],[("n",.int)]⟩ (stepWith [])) rfl

theorem testTree (i : Nat) (rev : Bool) (name : String) :
    GuardTree (test i rev name) (testMarks i rev) (testMarks i rev) 3 := by
  cases rev
  · exact .grouped (.test _ (.inl rfl)
      (.plain (.field .receiver ⟨i,i+4⟩ (ident name (i+5)) ⟨i,i+6⟩)) (.plain (.lit _ _))) (by decide)
  · exact .grouped (.test _ (.inl rfl) (.plain (.lit _ _))
      (.plain (.field .receiver ⟨i+5,i+9⟩ (ident name (i+10)) ⟨i+5,i+11⟩))) (by decide)

theorem tree (swap rev : Bool) (name : String) :
    GuardTree (condition swap rev name) (marks swap rev) (flat swap rev) 5 := by
  have lit := GuardTree.grouped (.lit true ⟨141,145⟩) (by decide)
  cases swap
  · exact .conj ⟨120,170⟩ (.conj ⟨120,145⟩ (localTree 120) lit) (testTree 150 rev name)
  · exact .conj ⟨120,170⟩ (.conj ⟨120,145⟩ (testTree 120 rev name) lit) (localTree 150)

theorem valid (swap rev : Bool) :
    ∃ src, Valid (graph swap rev) "demo" src ∧ src.size = ⟨61,if swap then 10 else 11⟩ := by
  suffices h : (bounded (graph swap rev) "demo").map Source.size = some ⟨61,if swap then 10 else 11⟩ by
    obtain ⟨_,ok,sz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,bounded_iff.mp ok,sz⟩
  cases swap <;> cases rev <;> decide +kernel

theorem active (swap rev : Bool) : ¬ Guarded.Prior (stepWith (guards swap rev)) :=
  Guarded.outside rfl (show (stepWith (guards swap rev)).2.body =
    .mk [.require (condition swap rev "n") ⟨116,171⟩] (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ from rfl)

theorem outside (swap rev : Bool) : ¬ ReceiverGuards.Coverage (graph swap rev) := by
  intro cov
  have shape : (stepWith (guards swap rev)).2.body =
      .mk (guards swap rev) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  obtain ⟨_,_,_,_,body,forms⟩ :=
    (cov _ (.head _) (stepWith (guards swap rev)) (.tail _ (.head _))).resolve_left (active swap rev)
  cases shape.symm.trans body
  obtain ⟨_,_,eq,run⟩ := forms _ (.head _)
  cases eq
  have miss : (Annotated.inspectRoot (condition swap rev "n")).isSome ≠ true := by
    cases swap <;> cases rev <;> decide +kernel
  obtain ⟨_,_,_,t⟩ := run.resolve_left miss
  generalize eq : ([] : LocalWrites) = paths at t
  cases t with
  | test _ cmp => cases cmp <;> contradiction
  | conj _ first last =>
    cases swap
    · cases first with
      | test _ cmp => cases cmp <;> contradiction
      | conj _ left _ => cases left
    · cases last

theorem rejected (swap rev collision : Bool) :
    let name := if collision then "x" else "j"
    let g := graphWith (guards swap rev name)
    GuardTree (condition swap rev name) (marks swap rev) (flat swap rev) 5 ∧
      wellFormed g ∧ (read g "demo").isNone := by
  intro name g
  refine ⟨tree _ _ _,?_⟩
  cases swap <;> cases rev <;> cases collision <;> decide +kernel

/-- Distinguish the flattened and direct spans in the final tables,
including the correct receiver slot and the sibling block's local read. -/
theorem recording {s st swap rev}
    (saved : Recorded s (stepWith (guards swap rev)) (result (marks swap rev) ⟨180,184⟩) st) :
    let cx := NamedLt.bound (stepWith (guards swap rev)) st
    let i := if swap then 120 else 150
    let j := if swap then 163 else 133
    ∃ id, st.names.get? s.state = some (.def_ id) ∧
    cx.tyAtRec cx.unit ⟨120,170⟩ = some .bool ∧
    cx.tyAtRec cx.unit ⟨120,145⟩ = none ∧
    cx.resAtRec cx.unit ⟨j,j+1⟩ = some (.local_ "x") ∧
    cx.tyAtRec cx.unit (if rev then ⟨i+5,i+9⟩ else ⟨i,i+4⟩) = some (.def_ id) ∧
    cx.tyAtRec cx.unit (if rev then ⟨i,i+4⟩ else ⟨i+5,i+9⟩) = none := by
  obtain ⟨id,_,_,_,owner,_,_,_,_,seen,absent,_⟩ := saved
  intro cx i j
  refine ⟨id,owner,seen.1 (⟨120,170⟩,.flag) (.tail _ (.head _)),?_,?_,?_,?_⟩
  · apply absent
    · cases swap <;> cases rev <;> unfold Syntax.Inside <;> decide
    · cases swap <;> cases rev <;>
        simp [result,marks,flat,testMarks,blockMarks,Writes.mark,Writes.thenWrite]
  · exact seen.2 (⟨j,j+1⟩,"x") (by cases swap <;> cases rev <;> exact .head _)
  · exact seen.1 ((if rev then ⟨i+5,i+9⟩ else ⟨i,i+4⟩),.state)
      (by cases swap <;> cases rev <;>
            simp [i,result,marks,flat,testMarks,blockMarks,Writes.mark,Writes.thenWrite])
  · apply absent
    · cases swap <;> cases rev <;> unfold Syntax.Inside <;> decide
    · cases swap <;> cases rev <;>
        simp [i,result,marks,flat,testMarks,blockMarks,Writes.mark,Writes.thenWrite]

theorem complete (swap rev : Bool) :
    ∃ src st t, Valid (graph swap rev) "demo" src ∧ Front.run (graph swap rev) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph swap rev) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧
      Recorded src.layout (stepWith (guards swap rev)) (result (marks swap rev) ⟨180,184⟩) st ∧
      (∀ k, 17 ≤ k → ∃ u, atFuel (stepWith (guards swap rev)) st (guards swap rev) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepWith (guards swap rev)) st (guards swap rev) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v,_⟩ := valid swap rev
  have others : ∀ j ∈ (fileWith (guards swap rev)).ast.items.flatMap headers,
      Guarded.Prior j ∨ j = stepWith (guards swap rev) := by
    change ∀ j ∈ [FuelCases.item false 0, stepWith (guards swap rev),
      FuelCases.item false 2,FuelCases.item false 3], _
    simp only [List.forall_mem_cons,List.not_mem_nil]
    have prev := FuelCases.coverage false (FuelCases.file false) (.head _)
    exact ⟨.inl ((prev _ (.head _)).resolve_right (by rintro ⟨_,_,bad⟩; contradiction)),
      .inr trivial,
      .inl ((prev _ (.tail _ (.tail _ (.head _)))).resolve_right (by rintro ⟨bad,_⟩; contradiction)),
      .inl ((prev _ (.tail _ (.tail _ (.tail _ (.head _))))).resolve_right
        (by rintro ⟨bad,_⟩; contradiction)),fun _ bad => bad.elim⟩
  obtain ⟨st,t,run,full,accepted,typed,retained,state,recorded,fuel,entry⟩ :=
    (tree swap rev "n").complete (h := stepWith (guards swap rev))
      (file := fileWith (guards swap rev)) (q := ⟨116,171⟩)
      (sp := ⟨180,184⟩) (outer := ⟨112,233⟩) (by decide) v rfl (.tail _ (.head _))
      rfl rfl others
  refine ⟨src,st,t,v,run,full,accepted,typed,retained,state,recorded,fuel,?_⟩
  rw [Compare.selectedWith v]
  exact entry

end Pipeline.Surface.Tr.Fragment.Witness.ReceiverConjunction
