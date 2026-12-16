import Pipeline.Surface.Tr.FragmentVariantDerive

/-! # Experimental F0019 / #248, consume recursive reads in the existing declaration loop -/

namespace Pipeline.Surface.Tr.Fragment.Variant.Deep
open _root_.Surface _root_.Surface.Check Syntax CoveredBody Inventory TypedTLA
open IntLet (inScope)

def focus : Site → Site
  | none => none
  | some (owner,l,r) => some (owner,leafAt 15 l,leafAt 15 r)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st t last : St}
  {g : Graph} {m : String} {f : SourceFile} {src : Source} {sites : Header → Site}

theorem enter_input {p} (kind : h.2.kind = .fn) (loc : Inside h.2.span p)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (basis : Basis s st) :
    Input s h [] id p (enterBody id h st) := by
  have b := basis.plain
  refine ⟨⟨basis.tables.transfer rfl rfl rfl,⟨b.cur,b.root,b.subs,b.structs,b.types⟩,
    basis.uses,basis.empty⟩,?_,Scope.start h id st,Variant.enter h id st,
    ⟨scalar.layout,scalar.concrete⟩,fun has => .self has ?_,?_,?_⟩
  · simp [enterBody,bodyContext,kind]
  · simp [enterBody,bodyContext,has]
  · intro q sub
    obtain ⟨i,j,k,x,y⟩ := ready.fresh (.head _) (loc.trans sub)
    exact ⟨i,j,k,x,y⟩
  · exact fun q sub => (ready.clear h (.head _) q (loc.trans sub)).monoRes _

theorem suffix (f : Frame h.2.span (enterBody id h st) t)
    (ready : LoopReady s id (h :: hs) st) (b : PlainScope t) :
    let mid := {leaveBody st t with cur := 0}
    LoopReady s id hs mid ∧ ∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid := by
  have scopeFrame : Frame h.2.span (inScope [] (enterBody id h st)) (inScope [] t) := by
    refine ⟨⟨f.units,f.model,f.specs,f.calls,f.defs,f.types,f.effects,f.opaqueTys,f.wants,f.mono,
      f.refs,f.pending,f.record,f.inMono,f.dispatch,f.fields⟩,f.names,f.ctors,f.consts,f.typeUnits,
      f.cur,f.withinKey,f.synthetic,by simp only [inScope,f.body],?_⟩
    intro q ne
    obtain ⟨a,c,d,e⟩ := f.outside q ne
    exact ⟨a,c,d,e⟩
  exact scopeFrame.suffix ready ⟨b.cur,b.root,b.subs,b.structs,b.types⟩

theorem predicate {ss e outer} (sig : Signature s h) (shape : h.2.body = .mk ss e outer)
    (plain : NamedLt.Plain last) (arity : parameterTypes id h.2 = [.def_ id])
    {t : Tm .empty (Pipeline.Model.selfTy .int) .bool}
    (run : trBlock 999 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) ss e = .ok ⟨.bool,t⟩) :
    statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState,NamedLt.context,plain.effects]; rfl
  unfold NamedLt.context at checked
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,checked,Bind.bind,Except.bind]
  change trBlockAt 1000 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .bool ss e = _
  rw [trBlockAt,run]
  rfl

theorem visit {label site} (v : Valid g m src) (hf : g.files = [f])
    (fields : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (source : SourceCase src.layout h site) : Visit src.layout h (focus site) := by
  rcases site with _ | ⟨owner,l,r⟩
  · exact Variant.visit (site := none) v hf fields mem source
  obtain ⟨ss,sp,outer,shape,kind,seen⟩ := source
  obtain ⟨n,chain,lim⟩ := derive v hf mem shape kind fields seen
  intro id st hs ready scalar basis ds
  obtain ⟨placed,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨p,sub,loc⟩ := placed.suffix shape
  have input := enter_input kind sub ready scalar basis
  obtain ⟨t,eid,run,_,frame,b,keep⟩ := chain.block (by decide) loc input (d := 99992) (by omega)
    (target := comparison h owner l r) (fun k => k id) outer
  let mid := {leaveBody st t with cur := 0}
  have reg : Region (enterBody id h st) (enterBody id h st) t mid p :=
    ⟨rfl,rfl,fun q _ => identical _ q,rfl,fun _ _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩⟩
  obtain ⟨next,prior⟩ := suffix (frame.widen sub) ready b.plain
  refine ⟨mid,?_,next,rfl,frame.typeUnits,prior,⟨frame.names,frame.ctors,frame.consts⟩,?_,
    fun last body => ⟨eid,(keep ready sub reg body).1⟩⟩
  · rw [bodyLoop_cons ready.scope sig hit]
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    change (blockAt checkDepth _ (some .bool)).run _ = _ at run
    rw [run]
    rfl
  intro last body plain layout
  constructor
  · intro _ act
    cases act.act.symm.trans kind
  intro _ arity
  obtain ⟨state,unit⟩ := Witness.Action.context_frame true h last
  obtain ⟨τ,ty,tm,ok⟩ := (keep ready sub reg body).2 (Scope.origin h last) state unit
    (Inventory.context_key true h last) plain layout 999 (by omega)
  change τ = .bool at ty
  subst τ
  exact ⟨tm,predicate sig shape plain arity ok⟩

/-- The required scalar layout follows from the initializer. Both
alternative continuations are predicates, so neither can discharge it. -/
theorem visits (v : Valid g m src) (hf : g.files = [f])
    (cases : ∀ h ∈ f.ast.items.flatMap headers, SourceCase src.layout h (sites h)) :
    ∃ label, src.layout.fields = [(label,.int)] ∧
      ∀ h ∈ f.ast.items.flatMap headers, Visit src.layout h (focus (sites h)) := by
  obtain ⟨file,_,_,_,_,_,id,st,p⟩ := prepare v
  have eq := List.singleton_inj.mp (hf.symm.trans p.file)
  subst file
  have t := p.plan.targets
  obtain ⟨o,mem,_⟩ := t.init.header
  have layout : ∃ label, src.layout.fields = [(label,.int)] := by
    have c := cases _ mem
    generalize sites (o,src.init.decl) = mark at c
    rcases mark with _ | ⟨owner,l,r⟩
    · rcases c with old | ⟨fn,_⟩
      · obtain ⟨old⟩ := old
        have arity := t.init.arity id
        rw [ite_eq_left (beq_self_eq_true _)] at arity
        exact Positions.init_fields old ((header_ranges v.2.1 hf).1 _ mem)
          (body_inputs v hf _ mem) ((signature_inputs v hf).typed _ mem) t.kinds.init arity st
      · cases fn.symm.trans t.kinds.init
    · obtain ⟨_,_,_,_,fn,_⟩ := c
      cases fn.symm.trans t.kinds.init
  obtain ⟨label,fields⟩ := layout
  exact ⟨label,fields,fun h mem => visit v hf fields mem (cases h mem)⟩

end Pipeline.Surface.Tr.Fragment.Variant.Deep
