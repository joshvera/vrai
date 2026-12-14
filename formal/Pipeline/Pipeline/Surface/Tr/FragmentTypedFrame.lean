import Pipeline.Surface.Tr.FragmentTypedChain
import Pipeline.Surface.Tr.FragmentTagLetCheck
import Pipeline.Surface.Tr.FragmentVariantVisit

/-! # Experimental F0019 / #248, lexical and recording frames for typed chains -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant
open IntLet (inScope)

/-- Index writes by the declaration state. The defaults make replay total.
Every use below also proves the matching name and layout, and every
constructor proves the slot, so a default cannot justify a read. -/
def eid (base : St) (o : String) : Nat :=
  match base.names.get? o with
  | some (.def_ i) => i
  | _ => 0

def index (base : St) (o x : String) : Nat :=
  match base.types[eid base o]? with
  | some ⟨_,.variant cs⟩ => (cs.findIdx? (·.name == x)).getD 0
  | _ => 0

def Owner (base : St) (o : String) :=
  base.names.get? o = some (.def_ (eid base o)) ∧
    ∃ ds, base.types[eid base o]? = some ⟨o,.variant (tagLayout ds)⟩

def put (base : St) (h : Header) (st : St) : Mark → St
  | .ctor o path sp =>
    written st (headerKey h) path.span sp (eid base o) (index base o (spelling path))
  | .use o r => TagLet.write h (eid base o) r st
  | .copy r => saveType (saveLocal st (headerKey h) r.path r.use.text) (headerKey h) r.ref .int
  | .number sp => saveType st (headerKey h) sp .int
  | .root o sp => saveType st (headerKey h) sp (.def_ (eid base o))

def replay (base : St) (h : Header) (ps : List Mark) (st : St) :=
  ps.foldl (put base h) st

def Read (base : St) (h : Header) (last : St) : Mark → Prop
  | .ctor o path sp => Owner base o ∧
    Reads last (headerKey h) o path sp (eid base o) (index base o (spelling path))
  | .use o r => Owner base o ∧ TagLet.ReadsLocal h last (eid base o) r
  | .copy r => ∀ cx : Cx, cx.key = headerKey h →
    {cx with st := last}.resAtRec 0 r.path = some (.local_ r.use.text) ∧
    {cx with st := last}.tyAtRec 0 r.ref = some .int
  | .number sp => ∀ cx : Cx, cx.key = headerKey h →
    {cx with st := last}.tyAtRec 0 sp = some .int
  | .root o sp => Owner base o ∧ ∀ cx : Cx, cx.key = headerKey h →
    {cx with st := last}.tyAtRec 0 sp = some (.def_ (eid base o))

/-- Sufficient for both disjoint siblings and the later BodyAt contract. -/
structure Preserves (p : Span) (st t : St) : Prop where
  types : t.types = st.types
  res : ∀ q, Inside p q → ∀ cx : Cx, {cx with st := t}.resAtRec 0 q =
    {cx with st := st}.resAtRec 0 q
  ty : ∀ q, Inside p q → ∀ cx : Cx, {cx with st := t}.tyAtRec 0 q =
    {cx with st := st}.tyAtRec 0 q

def Kept (base : St) (h : Header) (p : Span) (st : St) (ps : List Mark) :=
  ∀ {last}, Preserves p st last → ∀ m ∈ ps, Read base h last m

structure Output (base : St) (s : Schema) (h : Header) (p : Span) (st t : St)
    (ps : List Mark) : Prop where
  frame : Frame p st t
  basis : Basis s t
  kept : Kept base h p t ps

/-- The full nearest tag lookup and the negative half for constructor fallback.
Formals are state values, so a tag hit must come from a lexical extension. -/
structure Context (base : St) (s : Schema) (h : Header) (ρ : Env) (p : Span) (st : St) : Prop where
  basis : Basis s st
  names : st.names = base.names
  types : st.types = base.types
  ctx : st.body.ctx = .fn
  free : Agrees ρ st
  hit : ∀ x o, ρ.lookup x = some (.tag o) → Owner base o ∧
    (st.body.scopes.findSome? fun sc => sc.lookup x) = some (.def_ (eid base o),.none)
  fresh : ∀ q, Inside p q → FreshType st (headerKey h) q
  empty : ∀ q, Inside p q → st.monoRes.get? (headerKey h,0,q.lo,q.hi) = none

variable {base st t z : St} {p q r : Span} {s : Schema} {h : Header} {ρ : Env}
  {sc : List (String × Check.Ty × Check.Opaque)} {ps ys : List Mark} {o : String}

theorem replay_scope (base h ps sc st) :
    replay base h ps (inScope sc st) = inScope sc (replay base h ps st) := by
  unfold replay
  induction ps generalizing st with
  | nil => rfl
  | cons m ps ih =>
    have step : put base h (inScope sc st) m = inScope sc (put base h st m) := by
      cases m <;> cases syn : st.synthetic <;>
        simp [put,TagLet.write,inScope,written,note,saveLocal,saveType,syn]
    rw [List.foldl_cons,step,ih,List.foldl_cons]

theorem Preserves.restrict (a : Preserves p st t) (sub : Inside p q) : Preserves q st t :=
  ⟨a.types,fun _ i => a.res _ (sub.trans i),fun _ i => a.ty _ (sub.trans i)⟩

theorem Preserves.before (a : Preserves p t z) (types : t.types = st.types)
    (same : ∀ r, Inside p r → SameAt st t r) : Preserves p st z :=
  ⟨a.types.trans types,fun r i cx => (a.res r i cx).trans ((same r i).resolved cx),
    fun r i cx => (a.ty r i cx).trans ((same r i).typed cx)⟩

theorem Output.widen (a : Output base s h q st t ps) (sub : Inside p q) :
    Output base s h p st t ps :=
  ⟨a.frame.widen sub,a.basis,fun l => a.kept (l.restrict sub)⟩

theorem Output.join (a : Output base s h q st t ps) (b : Output base s h r t z ys)
    (x : Inside p q) (y : Inside p r) (sep : Variant.Apart q r) :
    Output base s h p st z (ps ++ ys) := by
  refine ⟨(a.frame.widen x).trans (b.frame.widen y),b.basis,?_⟩
  intro last l m mem
  rcases List.mem_append.mp mem with i | i
  · exact a.kept ((l.restrict x).before b.frame.types (fun w j => b.frame.outside w (sep w j))) m i
  · exact b.kept (l.restrict y) m i

theorem Output.strip (a : Output base s h p (inScope sc st) (inScope sc t) ps)
    (body : t.body = st.body) : Output base s h p st t ps := by
  have f := a.frame
  have b := a.basis
  refine ⟨⟨⟨f.units,f.model,f.specs,f.calls,f.defs,f.types,f.effects,f.opaqueTys,f.wants,f.mono,
    f.refs,f.pending,f.record,f.inMono,f.dispatch,f.fields⟩,f.names,f.ctors,f.consts,f.typeUnits,
    f.cur,f.withinKey,f.synthetic,body,?_⟩,
    ⟨b.tables.transfer rfl rfl rfl,⟨b.plain.cur,b.plain.root,b.plain.subs,b.plain.structs,b.plain.types⟩,
      b.uses,b.empty⟩,fun l => a.kept ⟨l.types,l.res,l.ty⟩⟩
  intro r ne
  obtain ⟨i,j,k,v⟩ := f.outside r ne
  exact ⟨i,j,k,v⟩

theorem Context.restrict (a : Context base s h ρ p st) (sub : Inside p q) :
    Context base s h ρ q st :=
  {a with fresh := fun _ i => a.fresh _ (sub.trans i), empty := fun _ i => a.empty _ (sub.trans i)}

theorem Context.slot (a : Context base s h ρ p st) (i : Inside p q) (f : Frame r st t)
    (same : SameAt st t q) : FreshType t (headerKey h) q := by
  have old := a.fresh _ i
  refine ⟨f.record.trans old.record,f.inMono.trans old.mono,f.withinKey.trans old.within,?_,?_⟩
  · rw [f.cur,a.basis.plain.cur,same.ty,← a.basis.plain.cur,old.span]
  · rw [f.cur,a.basis.plain.cur,same.monoTy,← a.basis.plain.cur,old.instanceKey]

theorem Context.after (a : Context base s h ρ p st) (b : Output base s h q st t ps)
    (sep : Variant.Apart p q) : Context base s h ρ p t := by
  have f := b.frame
  refine ⟨b.basis,f.names.trans a.names,f.types.trans a.types,f.body ▸ a.ctx,?_,?_,
    fun r i => a.slot i f (f.outside _ (sep r i)),
    fun r i => ((f.outside _ (sep r i)).monoRes _).trans (a.empty r i)⟩
  · unfold Agrees
    rw [f.body]
    exact a.free
  · rw [f.body]
    exact a.hit

theorem Context.scope (a : Context base s h ρ p st) :
    Context base s h ρ p (inScope [] st) := by
  refine ⟨a.basis.scope _,a.names,a.types,a.ctx,?_,?_,?_,a.empty⟩
  · intro x miss
    simpa [inScope] using a.free _ miss
  · intro x w hit
    exact a.hit _ _ hit
  · intro q sub
    obtain ⟨u,v,w,x,y⟩ := a.fresh q sub
    exact ⟨u,v,w,x,y⟩

theorem Context.push (a : Context base s h ρ p (inScope sc st)) (x : String) (own : Owner base o) :
    Context base s h ((x,.tag o) :: ρ) p (inScope ((x,.def_ (eid base o),.none) :: sc) st) := by
  have b := a.basis
  refine ⟨⟨b.tables.transfer rfl rfl rfl,⟨b.plain.cur,b.plain.root,b.plain.subs,b.plain.structs,
    b.plain.types⟩,b.uses,b.empty⟩,a.names,a.types,a.ctx,?_,?_,?_,a.empty⟩
  · intro y miss
    by_cases eq : y = x
    · simp [eq] at miss
    have ne := beq_eq_false_iff_ne.mpr eq
    simp only [List.lookup_cons,ne] at miss
    simpa only [inScope,List.findSome?_cons,List.lookup_cons,ne] using a.free y miss
  · intro y w hit
    by_cases eq : y = x
    · subst y
      simp at hit
      subst w
      exact ⟨own,by simp [inScope]⟩
    have ne := beq_eq_false_iff_ne.mpr eq
    simp only [List.lookup_cons,ne] at hit
    simpa only [inScope,List.findSome?_cons,List.lookup_cons,ne] using a.hit y w hit
  · intro q sub
    obtain ⟨u,v,w,x,y⟩ := a.fresh q sub
    exact ⟨u,v,w,x,y⟩

end Pipeline.Surface.Tr.Fragment.TypedChain
