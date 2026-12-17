import Pipeline.Surface.Tr.Whole.Records.ConstantValues
import Pipeline.Surface.Tr.Whole2.Initial

/-! Coverage is a closed grammar, independent of the chosen body proofs.
No catch-all rule for expressions, statements, requests or unused definitions. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Whole2 (Ref)

namespace Constants

def callee (cx : Cx) (key : String) (unit : Nat) : Cx :=
  { st := cx.st, unit, key, fn := cx.freshScope key, stack := key :: cx.stack,
    recs := cx.recs, tempDepth := cx.tempDepth, consts := cx.consts }

/-- Fuel is that of tr, including the asymmetric trBinary equality rule.
Nullary ordinary calls spend tr, trCall, inlineFn, bindParams and trBlock.
The callee path has a callable signature, no standalone value type. -/
inductive Walk (ds : List Atoms.Binding) (cs : List Binding) :
    Cx → Nat → SExpr → List Site → Prop where
  | leaf (h : Source ds cs cx k e v uses) : Walk ds cs cx k e uses
  | receiver : Walk ds cs cx (k+1) (.mk .selfValue sp) []
  | localName {cx : Cx} {x : Ident}
      (res : cx.resAtRec cx.unit sp = some (.local_ x.text))
      (ty : cx.tyAtRec cx.unit sp = some t) (bound : cx.locals.lookup x.text = some y) :
      Walk ds cs cx (k+2) (pathAt x sp) []
  | field {v : Value} {cx : Cx} {x : Ident} {id : Nat}
      (ty : cx.tyAtRec cx.unit sp = some (.def_ id))
      (slot : cx.st.types[id]? = some ⟨owner,.struct [⟨x.text,v.check⟩]⟩)
      (child : Source ds cs cx k e v uses) :
      Walk ds cs cx (k+4) (.mk (.struct p [] [(x,some e)] none) sp) uses
  | equal (left : Walk ds cs cx (k+1) a xs) (right : Walk ds cs cx k b ys)
      (lhs : bvAt cx a.sp = none) (rhs : bvAt cx b.sp = none) :
      Walk ds cs cx (k+3) (.mk (.binary .eq a b) sp) (xs ++ ys)
  | call {cx : Cx} {p : _root_.Surface.Path} {f : SFn}
      (res : cx.resAtRec cx.unit p.span = some (.fn key))
      (table : cx.st.fnDefs.get? key = some (f,u))
      (sig : cx.st.callables.get? key = some (.fn [] t))
      (ty : cx.tyAtRec cx.unit sp = some t)
      (kind : f.kind = .fn) (free : f.selfParam = none) (args : f.params = [])
      (fresh : cx.stack.contains key = false) (ordinary : cx.recs.lookup key = none)
      (body : f.body = .mk [] tail outer)
      (child : Walk ds cs (callee cx key u) k tail uses) :
      Walk ds cs cx (k+5) (.mk (.call (.mk (.path p) loc) []) sp) uses

/-- The only supported statement is a single unannotated predicate let.
Its tail is checked under the extended locals, after the initializer. -/
inductive Predicate (ds : List Atoms.Binding) (cs : List Binding) (cx : Cx) :
    SBlock → List Site → Prop where
  | tail (hit : Walk ds cs cx 998 e uses) : Predicate ds cs cx (.mk [] e outer) uses
  | bind {x : Ident} (value : Walk ds cs cx 997 e xs)
      (body : Walk ds cs (cx.bind x.text) 997 tail ys) :
      Predicate ds cs cx (.mk [.let_ (.mk (.path ⟨[x],pat⟩) loc) none e sp] tail outer) (xs ++ ys)

def Action (ds : List Atoms.Binding) (cs : List Binding) (cx : Cx) (r : Ref) (uses : List Site) :=
  ∃ e outer, r.decl.body = .mk [] e outer ∧ Walk ds cs cx 998 e uses

/-- A separate pass checks even unused declarations in a closed root context.
Each actual expansion is checked again at its own fuel and function key. -/
def Bound (p : Input) (ds : List Atoms.Binding) (cs : List Binding) (b : Binding)
    (uses : List Site) :=
  ∃ v : Value, b.ty = v.check ∧ Front.lay p.st Front.layDepth b.ty = some v.layout ∧
    Source ds cs {st := p.st, unit := 0, fn := "", consts := [b.key]} 1000 b.value v uses

def receiverCx (p : Input) (r : Ref) := (r.cx p.st).bindState r.decl

end Constants

open Constants

/-- Lists are concatenated in declaration binding order, action order, then
request order, preserving duplicates even for repeated predicate requests. -/
def ValueCoverage (p : Input) (ds : List Atoms.Binding) (cs : List Constants.Binding)
    (uses : List Site) :=
  ∃ (defs : Constants.Binding → List Site) (first later : List Site) (tests : Ref → List Site),
    (∀ b ∈ cs, Constants.Bound p ds cs b (defs b)) ∧
    Constants.Action ds cs (p.init.cx p.st) p.init first ∧
    Constants.Action ds cs (receiverCx p p.next) p.next later ∧
    (∀ r ∈ p.predicates, Predicate ds cs (receiverCx p r) r.decl.body (tests r)) ∧
    uses = cs.flatMap defs ++ first ++ later ++ p.predicates.flatMap tests

def ConstantReads (st : Check.St) (cs : List Constants.Binding) (uses : List Site) :=
  ∀ s ∈ uses, s.cx.st = st ∧ Constants.Read cs s

namespace Constants
variable {ds : List Atoms.Binding} {cs : List Binding} {p : Input} {cx : Cx}
  {xs ys : List Site} {st : Check.St}

theorem append (a : ConstantReads st cs xs) (b : ConstantReads st cs ys) :
    ConstantReads st cs (xs ++ ys) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (a s) (b s)

theorem Walk.reads {k e} (w : Walk ds cs cx k e xs) (plain : NamedLt.Plain cx.st)
    (tables : Atoms.Tables cx.st ds) (slots : ∀ b ∈ cs, Slot cx.st b) :
    ConstantReads cx.st cs xs := by
  induction w with
  | leaf h | field _ _ h => exact (h.sound plain tables slots).2
  | receiver | localName => simp [ConstantReads]
  | equal _ _ _ _ ih jh => exact append (ih plain tables slots) (jh plain tables slots)
  | call _ _ _ _ _ _ _ _ _ _ _ ih => exact ih plain tables slots

theorem Predicate.reads {body} (w : Predicate ds cs cx body xs) (plain : NamedLt.Plain cx.st)
    (tables : Atoms.Tables cx.st ds) (slots : ∀ b ∈ cs, Slot cx.st b) :
    ConstantReads cx.st cs xs := by
  cases w with
  | tail h => exact h.reads plain tables slots
  | bind a b => exact append (a.reads plain tables slots) (b.reads plain tables slots)

theorem collect (plain : NamedLt.Plain p.st) (tables : Atoms.Tables p.st ds)
    (slots : ∀ b ∈ cs, Slot p.st b)
    (coverage : ValueCoverage p ds cs xs) : ConstantReads p.st cs xs := by
  obtain ⟨defs,first,later,tests,values,⟨_,_,_,i⟩,⟨_,_,_,n⟩,preds,rfl⟩ := coverage
  have scope (r : Ref) : (receiverCx p r).st = p.st := by
    unfold receiverCx Cx.bindState
    split <;> rfl
  have atSite (r : Ref) : NamedLt.Plain (receiverCx p r).st ∧ Atoms.Tables (receiverCx p r).st ds ∧
      ∀ b ∈ cs, Slot (receiverCx p r).st b := by rw [scope]; exact ⟨plain,tables,slots⟩
  refine append (append (append ?_ (i.reads plain tables slots)) ?_) ?_
  · intro site mem
    obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,_,src⟩ := values b hb
    exact (src.sound plain tables slots).2 site hit
  · obtain ⟨a,b,c⟩ := atSite p.next
    simpa only [scope] using n.reads a b c
  · intro site mem
    obtain ⟨r,hr,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨a,b,c⟩ := atSite r
    simpa only [scope] using (preds r hr).reads a b c site hit

end Constants

theorem constantsComplete {ds cs g m p uses} {grammar : Grammar}
    (rules : Sound grammar) (v : Valid (FromConstants ds cs) g m p)
    (h : Covered grammar p) (coverage : ValueCoverage p ds cs uses) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t ∧
      AtomDomains p.st ds ∧ ConstantReads p.st cs uses := by
  have f := v.frameEvidence
  obtain ⟨t,front,tr,ok,layout,typed,kept⟩ :=
    completeOfReadings rules v h (readings f) (ignored f)
  exact ⟨t,front,tr,ok,layout,typed,kept,⟨f.tables,fun _ mem => f.tables.meaning v.plain mem⟩,
    collect v.plain f.tables f.slots coverage⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records
