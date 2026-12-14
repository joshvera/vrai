import Pipeline.Surface.Tr.Preservation.ScalarVerdict

/-! # Experimental #249, a variable action block in the four-method request

The method extent, signature positions and block span enter the file
walk and the checker. Keep the actual header through request lowering.
Only the block check itself ignores the enclosing delimiters.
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

/-- Byte locations of the method envelope and the three signature tokens.
The names, arity, receiver mode and return type stay fixed. -/
structure MethodSites where
  extent : Span
  name : Nat
  receiver : Nat
  result : Nat

namespace MethodSites

def standard : MethodSites := ⟨⟨89,233⟩,96,101,110⟩

def header (m : MethodSites) (b : Span) (ss : List SStmt) (e : SExpr) : Header :=
  (some (Witness.ident "S" 42),
    { Witness.step "val" with
      span := m.extent, name := Witness.ident "step" m.name,
      selfParam := Witness.receiver m.receiver, ret := Witness.ty "S" m.result, body := .mk ss e b })

def impl (m : MethodSites) (b : Span) (ss : List SStmt) (e : SExpr) : ImplItem :=
  { Witness.methods "val" with items :=
    [(start "val").2,(m.header b ss e).2,allowed.2,safe.2] }

def input (m : MethodSites) (b : Span) (ss : List SStmt) (e : SExpr) :=
  Witness.withMethods (m.impl b ss e)

variable {m : MethodSites}

theorem fixed_selection (v : Valid (m.input b ss e) "demo" src) : src.init = ⟨["S","start"],(start "val").2⟩ ∧
    src.constraint = ⟨["S","allowed"],allowed.2⟩ ∧ src.invariant = ⟨["S","safe"],safe.2⟩ ∧
    src.next.decl = (m.header b ss e).2 := by
  have readOk := v.1
  unfold read at readOk
  dsimp only [input, Witness.withMethods] at readOk
  simp only [List.filterMap_cons, List.filterMap_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, pure, Option.some.injEq] at readOk
  obtain ⟨_,_,_,_,_,_,_,requests,_,_,rfl⟩ := readOk
  have selected := congrArg (Option.map (fun t => (t.1.init,t.1.constraint,t.1.invariant,t.1.next.decl))) requests
  have eq := Prod.mk.inj (Option.some.inj selected.symm)
  exact ⟨eq.1,(Prod.mk.inj eq.2).1,Prod.mk.inj (Prod.mk.inj eq.2).2⟩

/-- Expose one successful child without duplicating the syntax walk.
Instantiate both reduction equations on the file walk itself. -/
private theorem child {walk : Nat → List (Option Span) → Option Nat}
    {lo x xs n} (h : walk lo (x :: xs) = some n)
    (miss : walk lo (none :: xs) = none)
    (hit : ∀ r, walk lo (some r :: xs) =
      (do guard (lo ≤ r.lo && r.lo < r.hi); walk r.hi xs)) :
    ∃ r, x = some r ∧ lo ≤ r.lo ∧ r.lo < r.hi ∧ walk r.hi xs = some n := by
  cases x with
  | none => rw [miss] at h; contradiction
  | some r =>
    rw [hit] at h
    simp [guard,Option.bind_eq_some_iff,failure] at h
    exact ⟨r,rfl,h.1.1,h.1.2,h.2⟩

structure Ordered (m : MethodSites) (b : Span) : Prop where
  afterStart : 84 ≤ m.extent.lo
  nameInside : m.extent.lo ≤ m.name
  receiverAfter : m.name + 4 ≤ m.receiver
  resultAfter : m.receiver + 4 ≤ m.result
  blockAfter : m.result + 1 ≤ b.lo
  inside : Syntax.Inside m.extent b
  beforeAllowed : m.extent.hi ≤ 238

theorem placed (wf : wellFormed (m.input b ss e)) :
    m.Ordered b ∧ Syntax.Suffix b ss e ∧
    ∃ d r, Syntax.Inside b r ∧ r.hi < b.hi ∧ Syntax.SuffixAt d r ss e := by
  obtain ⟨placed,order⟩ := header_ranges wf (f := fileOf (m.impl b ss e)) rfl
  have p := placed (m.header b ss e) (.tail _ (.head _))
  change List.Pairwise _ [start "val",m.header b ss e,allowed,safe] at order
  obtain ⟨prior,rest⟩ := List.pairwise_cons.mp order
  have before : 84 ≤ m.extent.lo := prior _ (.head _)
  have after : m.extent.hi ≤ 238 := (List.pairwise_cons.mp rest).1 _ (.head _)
  unfold Syntax.Placed at p
  change (do
    guard (m.extent.lo < m.extent.hi)
    let last ← (_ : Option Nat)
    guard (last ≤ m.extent.hi)
    return m.extent : Option Span) = some m.extent at p
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at p
  obtain ⟨_,_,n,h,_,stop,_⟩ := p
  change (_ : Nat → List (Option Span) → Option Nat) m.extent.lo [_,_,_,_] = some n at h
  obtain ⟨name,hn,first,_,h⟩ := child h (by rfl') (by intro r; rfl')
  obtain ⟨self,hs,second,_,h⟩ := child h (by rfl') (by intro r; rfl')
  obtain ⟨ty,ht,third,_,h⟩ := child h (by rfl') (by intro r; rfl')
  obtain ⟨r,hx,l,len,last⟩ := child h (by rfl') (by intro r; rfl')
  with_unfolding_all change some r.hi = some n at last
  obtain rfl := Option.some.inj last
  change (do guard (_ : Prop); return (Witness.ident "step" m.name).span : Option Span) = some name at hn
  change some (⟨m.receiver,m.receiver+4⟩ : Span) = some self at hs
  change (do
    guard (_ : Prop)
    let k ← (_ : Option Nat)
    guard (k ≤ (Witness.ident "S" m.result).span.hi)
    return (Witness.ident "S" m.result).span : Option Span) = some ty at ht
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hn ht
  obtain ⟨_,_,rfl⟩ := hn
  obtain rfl := Option.some.inj hs
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ht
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
  change m.extent.lo ≤ m.name at first
  change m.name + 4 ≤ m.receiver at second
  change m.receiver + 4 ≤ m.result at third
  change m.result + 1 ≤ b.lo at l
  exact ⟨⟨before,first,second,third,l,⟨by omega,len,stop⟩,after⟩,
    ⟨tail,hi,read,run,room⟩,outer.suffix⟩

/-- The hit list is unchanged. Negative information and arithmetic
dispatch are restricted to the actual enclosing method. -/
def RecordedIn (region : Span) (id : Nat) (st : Check.St) (ps : TypeWrites) : Prop :=
  Mixed.Reads id (Capture.stepCx st) ps ∧
  ∀ p, Syntax.Inside region p → (∀ w ∈ ps, p ≠ w.1) →
    (Capture.stepCx st).tyAtRec 0 p = none

/-- Uniform consequence of the exact hits and misses in the action.
Only instantiated at numeric dispatch sites. -/
def DispatchIn (region : Span) (st : Check.St) : Prop :=
  ∀ p, Syntax.Inside region p → bvAt (Capture.stepCx st) p = none

structure TraceIn (m : MethodSites) (b : Span) (ss : List SStmt) (e : SExpr)
    (ps : TypeWrites) (xs : LocalWrites) : Prop where
  positions : Mixed.Range m.extent ps
  paths : Mixed.LocalRange m.extent xs
  run : ∀ {s id st}, Recording.Slots s (m.header b ss e) id st ps →
    (Check.stepBlock (.mk ss e b) (.def_ id)).run st =
      .ok ((), Mixed.write id (headerKey (m.header b ss e)) st ps xs)
  form : ∀ {id st}, Mixed.Reads id (Capture.stepCx st) ps → DispatchIn m.extent st →
    Mixed.Names (Capture.stepCx st) xs →
    Preservation.Body id "n" (Capture.stepCx st) Γ 16 1000 ss e

def CorrespondsIn (region : Span) (g : Graph) (src : Source) (ps : TypeWrites) (t : TFull) : Prop :=
  ∃ last id, Front.run g "demo" = .ok last ∧ last.stateTy = some (.def_ id) ∧
    Witness.Action.Layout id (stepCx last) ∧ RecordedIn region id last ps ∧
    trFull last = .ok t ∧ accept g "demo" = .ok t ∧
    t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
    ∀ n, Same "n" (successors src (row "n" n)) (t.model.M.evA (targetEnv n) t.model.M.next)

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

private theorem advance (t : TraceIn m b ss e ps xs) {s : Schema} {hs : List Header}
    (ready : LoopReady s id (m.header b ss e :: hs) st)
    (scalar : CoveredBody.Scalar s id st) (state : s.state = "S")
    (fields : s.fields = [("n",.int)]) (ds : List Check.Diag) :
    let h := m.header b ss e
    let mid := Mixed.finishParams ps xs id h st
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧
      ∀ last, Positions.BodyAt h mid last → RecordedIn m.extent id last ps ∧
        Mixed.Names (Capture.stepCx last) xs ∧
        (NamedLt.Plain last → CoveredBody.Scalar s id last → DispatchIn m.extent last) := by
  let h := m.header b ss e
  have p := ready.scope.plain
  have hit := ready.scope.hit
  rw [state] at hit
  have slots : Recording.Slots s h id (enterBody id h st) ps :=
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
theorem accepted (trace : TraceIn m b ss e ps xs) (v : Valid (m.input b ss e) "demo" src)
    {next : Step}
    (exactStep : ∀ {id last}, Mixed.Reads id (stepCx last) ps → DispatchIn m.extent last →
      Mixed.Names (stepCx last) xs → Layout src.layout id (stepCx last) "n" →
      blockTr Γ (stepCx last) 1000 ss e = .ok next) :
    ∃ t, CorrespondsIn m.extent (m.input b ss e) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target next ∧
      ∃ last, Front.run (m.input b ss e) "demo" = .ok last ∧ Mixed.Names (stepCx last) xs := by
  have sel := select_methods (i := m.impl b ss e) v
  obtain ⟨f,mo,sp,us,ys,paths,id,st,p⟩ := prepare v
  have eq : f = fileOf (m.impl b ss e) := List.singleton_inj.mp p.file.symm
  subst f
  have order : (fileOf (m.impl b ss e)).ast.items.flatMap headers =
      [start "val",m.header b ss e,allowed,safe] := rfl
  have ready := recording_start v p.file p.start
  rw [order] at ready
  obtain ⟨beforeStart,tailOrder⟩ := List.pairwise_cons.mp ready.ordered
  have afterStep := (List.pairwise_cons.mp tailOrder).1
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
  have atStart := body_at (f := fileOf (m.impl b ss e)) (h := start "val")
    (by rw [order]; exact .head _)
    (((keepStep _ (beforeStart _ (.head _))).trans (frame _ (by decide))).trans (keep (by decide)))
    run.lower.stable run.lower.reads
  have atEnd := body_at (f := fileOf (m.impl b ss e)) (h := safe)
    (by rw [order]; simp) (Earlier.refl _ checked) run.lower.stable run.lower.reads
  have atNext := body_at (f := fileOf (m.impl b ss e)) (h := m.header b ss e)
    (by rw [order]; exact .tail _ (.head _))
    ((frame _ (afterStep _ (.head _))).trans (keep (afterStep _ (.tail _ (.head _)))))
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
  have built := (selected_block (st := last) (i := m.impl b ss e) v params body run.plain.effects).trans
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
    retained_next (i := m.impl b ss e) v params body target (trace.form reads.1 dispatch locals) kept int⟩,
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

end MethodSites

/- The earlier variable-block interface uses the original method sites. -/
theorem fixed_selection (v : Valid (input b ss e) "demo" src) : src.init = ⟨["S","start"],(start "val").2⟩ ∧
    src.constraint = ⟨["S","allowed"],allowed.2⟩ ∧ src.invariant = ⟨["S","safe"],safe.2⟩ ∧
    src.next.decl = (header b ss e).2 :=
  MethodSites.fixed_selection (m := .standard) (b := b) (ss := ss) (e := e) v

theorem placed (wf : wellFormed (input b ss e)) :
    111 ≤ b.lo ∧ Syntax.Inside ⟨89,233⟩ b ∧ Syntax.Suffix b ss e ∧
    ∃ d r, Syntax.Inside b r ∧ r.hi < b.hi ∧ Syntax.SuffixAt d r ss e := by
  obtain ⟨order,seq,strict⟩ :=
    MethodSites.placed (m := .standard) (b := b) (ss := ss) (e := e) wf
  exact ⟨order.blockAfter,order.inside,seq,strict⟩

theorem accepted (trace : Trace ss e ps xs) (v : Valid (input b ss e) "demo" src)
    {next : Step}
    (exactStep : ∀ {id last}, Mixed.Reads id (stepCx last) ps → Dispatch last →
      Mixed.Names (stepCx last) xs → Layout src.layout id (stepCx last) "n" →
      blockTr Γ (stepCx last) 1000 ss e = .ok next) :
    ∃ t, Corresponds (input b ss e) src ps t ∧ t.invNames = ["safe"] ∧
      t.model.M = Capture.target next ∧
      ∃ last, Front.run (input b ss e) "demo" = .ok last ∧ Mixed.Names (stepCx last) xs := by
  refine MethodSites.accepted (m := .standard) (b := b) (ss := ss) (e := e)
    (ps := ps) (xs := xs) ⟨trace.positions,trace.paths,?_,trace.form⟩ v exactStep
  rintro s id st ⟨⟨scalar,self,unique,fresh⟩,plain,owner,fields⟩
  exact trace.run (s := s) ⟨⟨scalar,self,unique,fresh⟩,plain,owner,fields⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt
