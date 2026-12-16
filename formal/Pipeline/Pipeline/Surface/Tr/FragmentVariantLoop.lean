import Pipeline.Surface.Tr.FragmentVariantTranslate
import Pipeline.Surface.Tr.FragmentExtendedTerms

/-! # Experimental F0019 / #248, threading the constructor environment through real producers -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface _root_.Surface.Check Syntax CoveredBody Inventory Witness.Action

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st mid last : St}
  {g : Graph} {m : String} {f : SourceFile} {src : Source}

/-- The annotation identifies which sites must additionally exhibit their
final constructor reads. Its contents are checked against source syntax. -/
abbrev Site := Option (String × SExpr × SExpr)

def SourceCase (s : Schema) (h : Header) : Site → Prop
  | none => Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ Inference.residual h.2.body = []
  | some (owner,l,r) => ∃ sp outer, h.2.body = .mk [] (.mk (.binary .eq l r) sp) outer ∧
      h.2.kind = .fn ∧ anchor s h [] 15 l r = some (.tag owner) ∧ gaps 15 [] l ++ gaps 15 [] r = []

def Recorded (h : Header) (last : St) (owner : String) (eid : Nat) (e : SExpr) :=
  ∃ path sp outer i, terminal e = some (path,sp,outer) ∧
    Reads last (headerKey h) owner path sp eid i ∧
    ∀ cx : Cx, cx.key = headerKey h → {cx with st := last}.tyAtRec 0 e.sp = some (.def_ eid)

def Result (h : Header) (last : St) : Site → Prop
  | none => True
  | some (owner,l,r) => ∃ eid, Recorded h last owner eid l ∧ Recorded h last owner eid r

theorem History.recorded {owner eid e w} (hist : History st mid h id owner eid e w)
    (loc : Located h.2.span e) (body : Positions.BodyAt h mid last) :
    Recorded h last owner eid e := by
  obtain ⟨path,sp,outer,i,eq,l,r,hit,root,_⟩ := hist
  have sub := Mixed.within loc
  exact ⟨path,sp,outer,i,eq,hit.transfer body (sub.trans l) (sub.trans r),
    fun cx key => (body.ty sub cx).trans (root cx key)⟩

private theorem covered_tables (c : CoveredBody h) (id : Nat) (st : St) :
    Unchanged st (c.finish id st) := by
  cases c with
  | visit v =>
    cases v with
    | @predicate _ _ _ spans _ _ =>
      have saved := saveBools_frame (enterBody id h st) (headerKey h) spans
      have names := congrArg St.names saved
      have ctors := congrArg St.ctors saved
      have consts := congrArg St.consts saved
      exact ⟨names,ctors,consts⟩
    | receiver | parameter =>
      cases syn : lawCopy h.1 h.2 <;>
        constructor <;> simp [CoveredBody.finish,RecordingCase.finish,leaveBody,saveType,saveLocal,syn,enterBody]
  | copy r ref _ _ =>
    cases ref <;> cases syn : lawCopy h.1 h.2 <;>
      constructor <;> simp [CoveredBody.finish,FieldCopy.finish,FieldCopy.written,FieldCopy.projected,
        FieldCopy.returned,FieldCopy.Base.note,leaveBody,saveType,saveLocal,syn,enterBody]
  | literal | binding | comparison =>
    cases syn : lawCopy h.1 h.2 <;>
      constructor <;> simp [CoveredBody.finish,IntRecord.finish,LocalRecord.finish,NamedLt.finish,FieldLt.written,
        LocalRecord.written,IntRecord.written,leaveBody,saveType,saveLocal,syn,enterBody]

/-- Strengthen the Inventory.Step traversal with an invariant supplied
by declaration installation and a postcondition on the final reads. -/
def VisitWith (s : Schema) (h : Header) (post : St → Prop) : Prop :=
  ∀ {id st hs}, LoopReady s id (h :: hs) st → Scalar s id st → Basis s st → ∀ ds : List Check.Diag,
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Unchanged st mid ∧ Saved s id h mid ∧
      ∀ last, Positions.BodyAt h mid last → post last

def Visit (s : Schema) (h : Header) (site : Site) : Prop :=
  VisitWith s h (fun last => Result h last site)

theorem covered (c : CoveredBody h) : Visit s h none := by
  intro id st hs ready scalar _ ds
  have placed := (ready.inputs h (.head _)).1
  obtain ⟨step,tail⟩ := c.advance ready scalar ds
  refine ⟨_,step,tail,c.restored id st,c.type_units id st,fun _ => c.keeps id st placed,
    covered_tables c id st,?_,fun _ _ => True.intro⟩
  intro last atBody plain layout
  refine ⟨?_,covered_predicate ready atBody plain layout⟩
  intro next act
  obtain ⟨_,fields,slot⟩ := layout.layout
  exact step_of_body (h := h) plain
    (act.body_of_reads ready (action_hits act ready atBody) fields plain slot)

theorem numeric {ss e outer w n} (shape : h.2.body = .mk ss e outer)
    (kind : h.2.kind = .fn) (ok : Grouped.Checked s h [] ss e w n) (lim : n ≤ 272) :
    Visit s h none := by
  intro id st hs ready scalar _ ds
  have placed := (ready.inputs h (.head _)).1
  obtain ⟨step,tail⟩ := ok.advance shape kind lim ready scalar ds
  obtain ⟨ranges,paths⟩ := ok.bounds shape placed
  have f := write_frame ranges.inside paths.1 (enterBody id h st) id (headerKey h)
  refine ⟨_,step,tail,rfl,f.typeUnits,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,
    ⟨f.names,f.ctors,f.consts⟩,?_,fun _ _ => True.intro⟩
  intro last atBody plain layout
  constructor
  · intro _ act
    cases act.act.symm.trans kind
  · exact fun _ arity => ok.predicate shape lim ready atBody plain layout arity

theorem visit {label site} (v : Valid g m src) (hf : g.files = [f])
    (fields : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (source : SourceCase src.layout h site) : Visit src.layout h site := by
  rcases site with _ | ⟨owner,l,r⟩ <;> simp only [SourceCase] at source
  · rcases source with old | ⟨kind,seen⟩
    · obtain ⟨c⟩ := old
      exact covered c
    cases shape : h.2.body with
    | mk ss e outer =>
      obtain ⟨_,_,ok,lim⟩ := Inference.of_valid v hf mem shape kind fields seen
      exact numeric shape kind ok lim
  obtain ⟨sp,outer,shape,kind,tag,seen⟩ := source
  obtain ⟨u,w,a,b,x,y,lim⟩ := of_valid v hf mem shape kind fields tag seen
  have eq : Equality src.layout h owner l r sp outer u w a b := ⟨shape,kind,x,y,lim⟩
  intro id st hs ready scalar basis ds
  obtain ⟨mid,eid,step,tail,mode,units,prior,tables,_,left,right⟩ :=
    eq.advance ready scalar basis ds
  refine ⟨mid,step,tail,mode,units,prior,tables,eq.saved ready left right,?_⟩
  intro last body
  have loc := (ready.inputs h (.head _)).1.tail shape
  obtain ⟨ll,rr,_,_⟩ := children loc
  exact ⟨eid,left.recorded (Sequential.raiseLoc loc.span ll) body,
    right.recorded (Sequential.raiseLoc loc.span rr) body⟩

variable {sites : Header → Site}

/-- A checker step with a consumer-specific observation at body exit.
The existing translation traversal instantiates it with Saved and reads. -/
def Advance (s : Schema) (h : Header) (post : Nat → St → Prop) : Prop :=
  ∀ {id st hs}, LoopReady s id (h :: hs) st → Scalar s id st → Basis s st → ∀ ds : List Check.Diag,
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Unchanged st mid ∧ post id mid

theorem advance_loop {post : Header → Nat → St → Prop} (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (basis : Basis s st)
    (forms : ∀ h ∈ hs, Advance s h (post h)) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds,checked) ∧
      Basis s checked ∧ Unchanged st checked ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ t, Earlier h.2.span.hi t checked ∧ Unchanged t checked ∧ post h id t := by
  induction hs generalizing st with
  | nil =>
    exact ⟨st,bodyLoop_nil _ _ ready.pending,basis,⟨rfl,rfl,rfl⟩,ordinary,rfl,
      fun cut _ => Earlier.refl cut st,by simp⟩
  | cons h hs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp forms
    obtain ⟨mid,step,tail,mode,units,keep,b,obs⟩ := head ready scalar basis ds
    have stable := (keep 0 (Nat.zero_le _)).toStable
    have next : Basis s mid := ⟨basis.tables.transfer stable.types b.names b.ctors,
      tail.scope.plain,by rw [stable.units,basis.uses],b.consts.trans basis.empty⟩
    obtain ⟨checked,run,final,tables,done,table,frame,remaining⟩ :=
      ih tail (scalar.transfer stable) mode next rest
    refine ⟨checked,step.trans run,final,b.trans tables,done,table.trans units,?_,?_⟩
    · intro cut late
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp late
      exact (keep cut first).trans (frame cut later)
    · exact List.forall_mem_cons.mpr
        ⟨⟨mid,frame _ (List.pairwise_cons.mp ready.ordered).1,tables,obs⟩,remaining⟩

theorem loop_with {post : Header → St → Prop} (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (basis : Basis s st)
    (forms : ∀ h ∈ hs, VisitWith s h (post h)) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds,checked) ∧
      Basis s checked ∧ Unchanged st checked ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ t, Earlier h.2.span.hi t checked ∧ Saved s id h t ∧
        ∀ last, Positions.BodyAt h t last → post h last := by
  obtain ⟨checked,run,b,u,mode,units,early,atExit⟩ :=
    advance_loop (post := fun h i t => Saved s i h t ∧ ∀ last, Positions.BodyAt h t last → post h last)
      ready scalar ordinary basis forms ds
  refine ⟨checked,run,b,u,mode,units,early,?_⟩
  intro h mem
  obtain ⟨t,keep,_,obs⟩ := atExit h mem
  exact ⟨t,keep,obs⟩

theorem loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (basis : Basis s st)
    (forms : ∀ h ∈ hs, Visit s h (sites h)) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds,checked) ∧
      Basis s checked ∧ Unchanged st checked ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ t, Earlier h.2.span.hi t checked ∧ Saved s id h t ∧
        ∀ last, Positions.BodyAt h t last → Result h last (sites h) :=
  loop_with (post := fun h last => Result h last (sites h)) ready scalar ordinary basis forms ds

theorem terms_with {post : Header → St → Prop} {label} (v : Valid g m src) (hf : g.files = [f])
    (fields : src.layout.fields = [(label,.int)])
    (source : ∀ h ∈ f.ast.items.flatMap headers, VisitWith src.layout h (post h)) :
    ∃ mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, post h last := by
  obtain ⟨file,mo,sp,xs,ys,ps,id,st,p⟩ := prepare v
  have ready := recording_start v p.file p.start
  have eq := List.singleton_inj.mp (hf.symm.trans p.file)
  subst file
  have basis : Basis src.layout st := by
    obtain ⟨other,o,_,z,hg,models,decl,_,b⟩ := start v
    have same := List.singleton_inj.mp (hg.symm.trans hf)
    subst other
    have model := List.singleton_inj.mp (models.symm.trans p.models)
    subst o
    rw [p.decl,Except.ok.injEq,Prod.mk.injEq] at decl
    exact decl.2.symm ▸ b
  have scalar := p.scalar label fields
  obtain ⟨checked,run,b,tables,mode,table,frame,results⟩ := loop_with (post := post) ready scalar
    p.start.fresh.synthetic basis source []
  have bodies : Check.defineCallables.run st = .ok ([],checked) := by
    rw [p.start.traversal,run]
  let last := ps.lowered id checked
  have r := p.finish v bodies (frame 0 (fun _ _ => Nat.zero_le _)).toStable b.plain.cur mode
  have layout := scalar.transfer r.stable
  have unit : last.typeUnits[id]? = some 0 := by
    have units : last.typeUnits = st.typeUnits := by
      simp only [last,Paths.lowered,Paths.withState,Paths.actions,Paths.write,Capture.resolve,table]
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot fields)
    rw [units,declaration_units v p.file p.models p.decl,Array.getElem?_replicate,ite_eq_left lt]
  have both (h) (mem : h ∈ f.ast.items.flatMap headers) :
      Translated h id last ∧ post h last := by
    obtain ⟨t,earlier,saved,read⟩ := results h mem
    have body := body_at mem earlier r.lower.stable r.lower.reads
    exact ⟨saved last body r.plain layout,read last body⟩
  have lower : Unchanged checked last := by
    constructor <;> simp only [last,Paths.lowered,Paths.withState,Paths.actions,Paths.write,Capture.resolve]
  have all : Translations f id last := fun h mem => (both h mem).1
  exact ⟨mo,sp,xs,ys,ps,id,st,checked,last,r,all,r.selected_terms layout unit all,
    tables.trans lower,fun h mem => (both h mem).2⟩

theorem terms_of_visits {label} (v : Valid g m src) (hf : g.files = [f])
    (fields : src.layout.fields = [(label,.int)])
    (source : ∀ h ∈ f.ast.items.flatMap headers, Visit src.layout h (sites h)) :
    ∃ mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Result h last (sites h) :=
  terms_with (post := fun h last => Result h last (sites h)) v hf fields source

theorem terms {label} (v : Valid g m src) (hf : g.files = [f])
    (fields : src.layout.fields = [(label,.int)])
    (source : ∀ h ∈ f.ast.items.flatMap headers, SourceCase src.layout h (sites h)) :
    ∃ mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Result h last (sites h) := by
  exact terms_of_visits (sites := sites) v hf fields fun h mem => visit v hf fields mem (source h mem)

end Pipeline.Surface.Tr.Fragment.Variant
