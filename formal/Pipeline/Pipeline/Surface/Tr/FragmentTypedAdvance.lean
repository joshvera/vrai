import Pipeline.Surface.Tr.FragmentTypedPair

/-! # Experimental F0019 / #248, typed chain steps under the real callable traversal -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant CoveredBody

variable {base st last : St} {h : Header} {s : Schema} {id : Nat} {hs : List Header}
  {p : Span} {ps : List Mark}

theorem Context.enter (kind : h.2.kind = .fn) (sub : Inside h.2.span p)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (basis : Basis s st) :
    Context st s h (Sequential.locals h []) p (enterBody id h st) := by
  have a := Deep.enter_input kind sub ready scalar basis
  refine ⟨a.basis,rfl,rfl,a.ctx,a.free,?_,a.fresh,a.empty⟩
  intro x o hit
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (x,SortTy.tag o) ∈ Sequential.locals h [] := by rw [eq]; simp
  simp [Sequential.locals] at mem

theorem Read.rebase {m} (read : Read base h last m) (names : last.names = base.names)
    (types : last.types = base.types) : Read last h last m := by
  have ids (o) : eid last o = eid base o := by simp only [eid,names]
  have slots (o x) : index last o x = index base o x := by simp only [index,types,ids]
  cases m <;> simp only [Read,Owner,names,types,ids,slots] at * <;> exact read

def endSpan (h : Header) : Span :=
  match h.2.body with
  | .mk _ e _ => e.sp

def Final (h : Header) (ps : List Mark) (last : St) :=
  Root h (endSpan h) .bool last ∧ ∀ m ∈ ps, Read last h last m

def After (h : Header) (post : St → Prop) (_ : Nat) (mid : St) :=
  ∀ last, Positions.BodyAt h mid last → Unchanged mid last → post last

/-- Lift a uniform block proof through the real callable traversal. Each
prefix induction discharges the block obligation at the checker depth. -/
theorem advance_block {ss e outer} (kind : h.2.kind = .fn)
    (shape : h.2.body = .mk ss e outer) (write : St → St → St)
    (checked : ∀ {base k p st}, SuffixAt k p ss e →
      Context base s h (Sequential.locals h []) p st →
      (blockAt checkDepth (.mk ss e outer) (some .bool)).run st =
        .ok ({ty := .bool},write base st) ∧
      Root h e.sp .bool (write base st) ∧ Output base s h p st (write base st) ps) :
    Advance s h (After h (Final h ps)) := by
  cases e
  intro id st hs ready scalar basis ds
  obtain ⟨placed,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨p,sub,loc⟩ := placed.suffix shape
  have a := Context.enter kind sub ready scalar basis
  obtain ⟨run,root,out⟩ := checked loc a
  let t := write st (enterBody id h st)
  let mid := {leaveBody st t with cur := 0}
  have frame := out.frame.widen sub
  obtain ⟨next,prior⟩ := Deep.suffix frame ready out.basis.plain
  refine ⟨mid,?_,next,rfl,frame.typeUnits,prior,⟨frame.names,frame.ctors,frame.consts⟩,?_⟩
  · rw [bodyLoop_cons ready.scope sig hit]
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    rw [run]
    rfl
  intro last body unchanged
  have keep : Preserves p t last :=
    ⟨body.keep.types,fun _ i => body.res (sub.trans i),fun _ i => body.ty (sub.trans i)⟩
  constructor
  · have pos := (placed.tail shape).span
    rw [endSpan,shape]
    exact fun cx k => (body.ty pos cx).trans (root cx k)
  · intro m mem
    exact (out.kept keep m mem).rebase (unchanged.names.trans frame.names)
      (body.keep.types.trans frame.types)

theorem advance_chain {ss e outer o n K} (kind : h.2.kind = .fn)
    (shape : h.2.body = .mk ss e outer)
    (chain : Chain s K (Sequential.locals h []) ss ps n) (lim : n ≤ 272)
    (finish : St → Finish) (laws : ∀ st, Framed (finish st))
    (endpoint : ∀ st, Terminal st s h o K e (some .bool) .bool (finish st)) :
    Advance s h (After h (Final h ps)) := by
  apply advance_block kind shape (fun st => applyPrefix st h (finish st) ss ps)
  intro base k p st loc a
  obtain ⟨run,_,root,out⟩ := chain.block loc a (d := 99992) (by omega)
    (laws base) (endpoint base) outer
  exact ⟨run,root,out⟩

theorem advance (kind : h.2.kind = .fn) (plan : Plan s h ps) :
    Advance s h (After h (Final h ps)) := by
  obtain ⟨ss,l,r,sp,outer,o,n,shape,chain,lim⟩ := plan
  exact advance_chain (o := o) kind shape chain lim (fun st => close st h l r sp)
    (fun st => framed_close st h l r sp) (fun st => compared st s h o l r sp)

end Pipeline.Surface.Tr.Fragment.TypedChain
