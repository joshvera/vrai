import Pipeline.Surface.Tr.Preservation.ScalarVerdict

/-! # Experimental #249, a variable action block in the four-method request

The enclosing method, signature and request are fixed. The block span is
part of the input to the file walk and the checker. The traversal below
keeps that header through request lowering. Only the block check itself
ignores the enclosing delimiter locations.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt
open _root_.Surface TypedTLA Inventory
open Capture (start allowed safe comparison stepCx)
open Fragment.Witness (fileOf select_methods)
open Witness.Action (context literal return_field)

def header (b : Span) (ss : List SStmt) (e : SExpr) : Header :=
  (some (Witness.ident "S" 42), { Witness.step "val" with body := .mk ss e b })

def impl (b : Span) (ss : List SStmt) (e : SExpr) : ImplItem :=
  { Witness.methods "val" with items :=
    [(start "val").2,(header b ss e).2,allowed.2,safe.2] }

def input (b : Span) (ss : List SStmt) (e : SExpr) := Witness.withMethods (impl b ss e)

variable {b : Span} {ss : List SStmt} {e : SExpr} {src : Source}
  {ps : TypeWrites} {xs : LocalWrites}

theorem fixed_selection (v : Valid (input b ss e) "demo" src) : src.init = ⟨["S","start"],(start "val").2⟩ ∧
    src.constraint = ⟨["S","allowed"],allowed.2⟩ ∧ src.invariant = ⟨["S","safe"],safe.2⟩ ∧
    src.next.decl = (header b ss e).2 := by
  have readOk := v.1
  unfold read at readOk
  dsimp only [input, Witness.withMethods] at readOk
  simp only [List.filterMap_cons, List.filterMap_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, pure, Option.some.injEq] at readOk
  obtain ⟨_,_,_,_,_,_,_,requests,_,_,rfl⟩ := readOk
  have selected := congrArg (Option.map (fun t => (t.1.init,t.1.constraint,t.1.invariant,t.1.next.decl))) requests
  have eq := Prod.mk.inj (Option.some.inj selected.symm)
  exact ⟨eq.1,(Prod.mk.inj eq.2).1,Prod.mk.inj (Prod.mk.inj eq.2).2⟩

-- Abstract the private ordered walk over the signature. Both reduction
-- equations are discharged at its actual definition in placed.
private theorem final_child {walk : Nat → List (Option Span) → Option Nat}
    {a c d x n} (h : walk 89 [a,c,d,x] = some n)
    (ha : a = some ⟨96,100⟩) (hc : c = some ⟨101,105⟩) (hd : d = some ⟨110,111⟩)
    (miss : walk 89 [some ⟨96,100⟩,some ⟨101,105⟩,some ⟨110,111⟩,none] = none)
    (hit : ∀ r, walk 89 [some ⟨96,100⟩,some ⟨101,105⟩,some ⟨110,111⟩,some r] =
      (do guard (111 ≤ r.lo && r.lo < r.hi); return r.hi)) :
    ∃ r, x = some r ∧ 111 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi = n := by
  rw [ha,hc,hd] at h
  cases x with
  | none => rw [miss] at h; contradiction
  | some r =>
    rw [hit] at h
    simp [guard,Option.bind_eq_some_iff,failure] at h
    exact ⟨r,rfl,h.1.1,h.1.2,h.2⟩

private theorem fromPair {x : Option Span} {lo hi : Nat}
    (h : x.map (fun s => (s.lo,s.hi)) = some (lo,hi)) : x = some ⟨lo,hi⟩ := by
  cases x with
  | none => contradiction
  | some s =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl

/-- Invert the actual last child of the fixed signature. Unlike
`Placed.suffix`, keep the identity of the block and the strict tail bound. -/
theorem placed (wf : wellFormed (input b ss e)) :
    111 ≤ b.lo ∧ Syntax.Inside ⟨89,233⟩ b ∧ Syntax.Suffix b ss e ∧
    ∃ d r, Syntax.Inside b r ∧ r.hi < b.hi ∧ Syntax.SuffixAt d r ss e := by
  have p := (header_ranges wf (f := fileOf (impl b ss e)) rfl).1 (header b ss e) (.tail _ (.head _))
  unfold Syntax.Placed at p
  change ((_ : Option Nat) >>= fun last => do guard (last ≤ 233); return (⟨89,233⟩ : Span)) = some ⟨89,233⟩ at p
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at p
  obtain ⟨n,h,_,stop,_⟩ := p
  change (_ : Nat → List (Option Span) → Option Nat) 89 [_,_,_,_] = some n at h
  obtain ⟨r,hx,l,len,rfl⟩ := final_child h
    (by
      change (_ : Ident → Option Span) (Witness.ident "step" 96) = _
      apply fromPair
      decide +kernel) rfl
    (by
      change (_ : _root_.Surface.TypeExpr → Option Span) (Witness.ty "S" 110) = _
      apply fromPair
      decide +kernel) (by rfl') (by intro r; rfl')
  have hit := hx
  change (do
    let tail ← (_ : Option Span)
    guard (tail.hi < b.hi)
    guard (b.lo < b.hi)
    let hi ← (_ : Option Nat)
    guard (hi ≤ b.hi)
    return b : Option Span) = some r at hx
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hx
  obtain ⟨tail,read,_,_,_,_,hi,run,_,room,rfl⟩ := hx
  simp [guard,failure] at stop room
  have inner : Syntax.Inside b b := ⟨Nat.le_refl _,len,Nat.le_refl _⟩
  -- Wrap the successful depth-16 walk in one expression node solely
  -- to apply Located.suffix. No extra fuel enters Valid or the checker.
  have outer : Syntax.Located b (.mk (.block (.mk ss e b)) b) := by
    refine ⟨16+1,b,?_,inner⟩
    with_unfolding_all change (do
      guard (b.lo < b.hi)
      let last ← (_ : Nat → List (Option Span) → Option Nat) b.lo [_]
      guard (last ≤ b.hi)
      return b : Option Span) = some b
    erw [hit]
    with_unfolding_all change (do
      guard (b.lo < b.hi)
      let last ← (do guard (b.lo ≤ b.lo && b.lo < b.hi); return b.hi : Option Nat)
      guard (last ≤ b.hi)
      return b : Option Span) = some b
    simp [guard,len]
  exact ⟨l,⟨by change 89 ≤ b.lo; omega,len,stop⟩,⟨tail,hi,read,run,room⟩,outer.suffix⟩

section
open _root_.Surface.Check
variable {id : Nat} {st : St}

private theorem local_units (key : String) (st : St) (xs : LocalWrites) :
    (Mixed.locals key st xs).typeUnits = st.typeUnits := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change (saveLocal (Mixed.locals key st xs) key w.1 w.2).typeUnits = _
    unfold saveLocal
    split <;> exact ih

private theorem advance (t : Trace ss e ps xs) {s : Schema} {hs : List Header}
    (ready : LoopReady s id (header b ss e :: hs) st)
    (scalar : CoveredBody.Scalar s id st) (state : s.state = "S")
    (fields : s.fields = [("n",.int)]) (ds : List Check.Diag) :
    let h := header b ss e
    let mid := Mixed.finishParams ps xs id h st
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧
      ∀ last, Positions.BodyAt h mid last → Recorded id last ps ∧
        Mixed.Names (Capture.stepCx last) xs ∧
        (NamedLt.Plain last → CoveredBody.Scalar s id last → Dispatch last) := by
  let h := header b ss e
  have p := ready.scope.plain
  have hit := ready.scope.hit
  rw [state] at hit
  -- Slots mention the original Trace header. The scope, fresh keys
  -- and owner below all come from the traversal at b.
  have slots : Recording.Slots s (stepHeader ss e) id (enterBody id h st) ps :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩, fun _ => .self rfl rfl, t.positions.unique,
      fun w mem => ready.fresh (.head _) (t.positions.inside w mem)⟩,
      ⟨p.cur,p.root,p.subs,p.structs,p.types⟩, hit, fields⟩
  refine ⟨?_, Mixed.written_suffix (xs := xs) ready t.positions.inside t.paths.1, rfl,
    (Mixed.frame id (headerKey h) (Mixed.locals (headerKey h) (enterBody id h st) xs) ps).2.2.2.1.trans
      (local_units _ _ _),
    fun _ late => Mixed.written_keeps (h := h) (xs := xs) t.positions.inside t.paths.1
      id st late, fun last body => ?_⟩
  · obtain ⟨_,_,sig,found,_⟩ := ready.inputs h (.head _)
    rw [bodyLoop_cons ready.scope sig found]
    have run : (checkBody id h.2).run (enterBody id h st) =
        .ok ((),Mixed.write id (headerKey h) (enterBody id h st) ps xs) := t.run slots
    rw [run]
    rfl
  · exact ⟨Mixed.written_types (h := h) (xs := xs) t.positions ready body,
      (Mixed.written_names (h := h) (ps := ps) t.paths ready body).1,
      fun plain scalar _ inside =>
        Mixed.written_no_bv (h := h) (xs := xs) t.positions ready body plain scalar inside⟩

end

private def zero : CoveredBody (start "val") :=
  .literal Capture.init rfl (sp := ⟨70,84⟩) rfl

private theorem zero_term {s id st hs last}
    (ready : LoopReady s id (start "val" :: hs) st)
    (body : Positions.BodyAt (start "val") (zero.finish id st) last)
    (plain : NamedLt.Plain last) (slot : last.types[id]? = some ⟨"S", Capture.state⟩) :
    stepActOf last .int (Capture.actionBehavior "val").init (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit 0)) := by
  let cx := context false (start "val") last
  have hits := action_hits (next := false) ⟨rfl,rfl⟩ ready body
  have pair : cx.tyAtRec cx.unit ⟨72,82⟩ = some (.def_ id) ∧
      cx.tyAtRec cx.unit ⟨79,80⟩ = some .int := by
    constructor <;> apply hits.ty (by unfold Syntax.Inside; decide)
    all_goals
      simp only [zero, CoveredBody.finish, IntRecord.finish, IntRecord.written, Capture.init,
        saveType, enterBody, leaveBody, ready.scope.plain.cur,
        show Check.lawCopy (start "val").1 (start "val").2 = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert, beq_iff_eq] <;> simp
  unfold stepActOf stepIn
  generalize f : trBlockA 1000 = block
  have fname : (start "val").2.name.text = "start" := rfl
  have fb : (start "val").2.body = .mk [] (Witness.ret 72 82 (.mk (.int 0) ⟨79,80⟩)) ⟨70,84⟩ := rfl
  simp only [Capture.actionBehavior, Bool.false_eq_true, ↓reduceIte, fname, fb, pure_bind, Steps.act]
  rw [← f]
  exact return_field (Γ := fun _ => none) (cx := cx) (ownerName := "S") (key := "n")
    (field := Witness.ident "n" 76) 994 (Witness.path "S" 72) ⟨plain,slot⟩ rfl pair.1
    (literal 993 0 plain pair.2)

private theorem allowed_term {last} (plain : NamedLt.Plain last) :
    statePredFn last .int (fun _ => none) (allowed.2,0,"S::allowed") =
      .ok (Tm.boolLit true) := by
  refine Capture.pred_fn (name := "allowed") (e := .mk (.bool true) ⟨265,269⟩)
    (span := ⟨263,271⟩) plain.effects rfl rfl rfl rfl ?_
  have p : NamedLt.Plain (Capture.predCx last "allowed").st := plain
  rw [tr, p.want]
  rfl

/-- Combine the four method checks in one traversal. The continuation
supplies an exact step term from the final reads, never an assumed table. -/
theorem accepted (trace : Trace ss e ps xs) (v : Valid (input b ss e) "demo" src)
    {next : Step}
    (exactStep : ∀ {id last}, Mixed.Reads id (stepCx last) ps → Dispatch last →
      Mixed.Names (stepCx last) xs → Layout src.layout id (stepCx last) "n" →
      blockTr Γ (stepCx last) 1000 ss e = .ok next) :
    ∃ t, Corresponds (input b ss e) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target next ∧
      ∃ last, Front.run (input b ss e) "demo" = .ok last ∧ Mixed.Names (stepCx last) xs := by
  have sel := select_methods (i := impl b ss e) v
  obtain ⟨f,mo,sp,us,ys,paths,id,st,p⟩ := prepare v
  have eq : f = fileOf (impl b ss e) := List.singleton_inj.mp p.file.symm
  subst f
  have order : (fileOf (impl b ss e)).ast.items.flatMap headers =
      [start "val",header b ss e,allowed,safe] := rfl
  have ready := recording_start v p.file p.start
  rw [order] at ready
  have scalar := p.scalar "n" sel.fields
  obtain ⟨first,atStep⟩ := zero.advance ready scalar []
  have before := zero.keeps id st (ready.inputs _ (.head _)).1 (Nat.zero_le _)
  obtain ⟨step,tail,_,unitN,keepStep,read⟩ :=
    advance trace atStep (scalar.transfer before.toStable) sel.state sel.fields []
  have through := before.trans (keepStep 0 (Nat.zero_le _))
  have permit : Extended allowed :=
    .inl ⟨.visit (.predicate rfl (outer := ⟨263,271⟩) (nest := .lit true ⟨265,269⟩) rfl)⟩
  obtain ⟨mid,allow,atSafe,_,unitP,frame,_⟩ :=
    permit.advance tail (scalar.transfer through.toStable) []
  have passed := through.trans (frame 0 (Nat.zero_le _))
  have cmp : ReceiverLt.Form comparison safe := ⟨⟨298,312⟩,rfl⟩
  obtain ⟨check,done⟩ := ReceiverLt.advance cmp atSafe (scalar.transfer passed.toStable) []
  have keep {cut : Nat} := ReceiverLt.keeps (cut := cut) cmp id mid (atSafe.inputs _ (.head _)).1
  let checked := ReceiverLt.finish comparison id safe mid
  have bodies : Check.defineCallables.run st = .ok ([],checked) := by
    rw [p.start.traversal,order,first,step,allow,check,bodyLoop_nil _ _ done.pending]
  have run := p.finish v bodies (passed.trans (keep (Nat.zero_le _))).toStable rfl rfl
  let last := paths.lowered id checked
  have layout := scalar.transfer run.stable
  have slot := layout.slot sel.fields
  rw [sel.state] at slot
  have atStart := body_at (f := fileOf (impl b ss e)) (h := start "val")
    (by rw [order]; exact .head _)
    (((keepStep _ (by change 84 ≤ 89; decide)).trans (frame _ (by decide))).trans (keep (by decide)))
    run.lower.stable run.lower.reads
  have atEnd := body_at (f := fileOf (impl b ss e)) (h := safe)
    (by rw [order]; simp) (Earlier.refl _ checked) run.lower.stable run.lower.reads
  have atNext := body_at (f := fileOf (impl b ss e)) (h := header b ss e)
    (by rw [order]; exact .tail _ (.head _))
    ((frame 233 (by decide)).trans (keep (by decide)))
    run.lower.stable run.lower.reads
  obtain ⟨reads,locals,clear⟩ := read last atNext
  have dispatch := clear run.plain layout
  have target : Witness.Action.Layout id (stepCx last) := ⟨run.plain,slot⟩
  have l : Layout src.layout id (stepCx last) "n" :=
    ⟨sel.fields,⟨run.plain,layout.slot sel.fields⟩,rfl⟩
  have unit : last.typeUnits[id]? = some 0 := by
    have units : last.typeUnits = st.typeUnits := by
      have invUnits : checked.typeUnits = mid.typeUnits := by
        simp [checked,ReceiverLt.finish,leaveBody,FieldLt.written,saveType,enterBody,
          show Check.lawCopy safe.1 safe.2 = false from rfl]
      simp only [last, Paths.lowered, Paths.withState, Paths.actions, Paths.write, Capture.resolve,
        invUnits,unitP,unitN,zero.type_units]
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot sel.fields)
    rw [units,declaration_units v p.file p.models p.decl,Array.getElem?_replicate,ite_eq_left lt]
  obtain ⟨i,c,a,decl⟩ := fixed_selection v
  have body : src.next.decl.body = .mk ss e b := by rw [decl]; rfl
  have params : src.next.decl.params = [] := by rw [decl]; rfl
  have built := (selected_block (st := last) (i := impl b ss e) v params body run.plain.effects).trans
    (exactStep reads.1 dispatch locals l)
  have init := zero_term ready atStart run.plain slot
  have allow := allowed_term run.plain
  have inv := ReceiverLt.translate cmp atSafe atEnd run.plain layout
  have terms : Terms src id last := by
    refine ⟨.int, Ta.ret (Tm.intLit 0),next,Tm.boolLit true,Capture.safeTerm,
      run.state_of layout,run.type_ok layout unit,?_,built,?_,?_⟩
    · change stepActOf last .int src.init.resolved _ false = _
      rw [i]
      exact init
    · rw [c]
      exact allow
    · rw [a]
      exact inv
  have requests := run.lower.result
  obtain ⟨t,full,typed,kept⟩ := requests.retention_iff.mpr terms
  have names : t.invNames = [src.invariant.decl.name.text] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,n,_⟩ := kept
    exact n
  have int := (Prod.mk.inj (Except.ok.inj
    ((requests.full_layout full names).1.symm.trans (run.state_of layout)))).2
  refine ⟨t,⟨last,id,run.front,requests.state,target,reads,full,run.acceptEq.trans full,typed,kept,int,
    retained_next (i := impl b ss e) v params body target (trace.form reads.1 dispatch locals) kept int⟩,
    by rw [names,a]; rfl,?_,last,run.front,locals⟩
  obtain ⟨u,n,r,w,f,g,h,j,model,_⟩ := kept
  rw [i] at f
  rw [c] at h
  rw [a] at j
  generalize t.model.S = S at int u n r w f g h j model
  subst S
  obtain rfl := Except.ok.inj (f.symm.trans init)
  obtain rfl := Except.ok.inj (g.symm.trans built)
  obtain rfl := Except.ok.inj (h.symm.trans allow)
  obtain rfl := Except.ok.inj (j.symm.trans inv)
  exact model

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt
