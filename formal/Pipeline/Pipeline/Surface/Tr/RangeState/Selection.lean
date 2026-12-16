import Pipeline.Surface.Tr.RangeState.Steps
import Pipeline.Surface.Tr.Preservation.ModelAssembly
import Pipeline.Surface.Tr.Preservation.ChoiceBridge
import Pipeline.Surface.Tr.Accept

/-! Selected declarations. A plan determines the source syntax, including
the actual method and reference spans. Its evidence is confined to graph
membership, a recording check and checker lookups. -/

namespace Pipeline.Surface.Tr.RangeState
open _root_.Surface TypedTLA
open Fragment.Preservation.Extension

def named (x : String) (sp : Span) : _root_.Surface.TypeExpr := .mk (.path (path x sp) []) sp

structure Header where
  name : Ident
  ret : Span
  body : Span
  whole : Span

structure Ref where
  owner : Span
  member : Span
  ref : Span
  key : Span
  entry : Span

def Ref.expr (r : Ref) (b : Bounds) (f : SFn) : SExpr :=
  .mk (.path ⟨[ident b.owner r.owner,ident f.name.text r.member],r.ref⟩) r.ref

def Ref.action (r : Ref) (k : String) (b : Bounds) (f : SFn) : _root_.Surface.ModelEntry :=
  .set (ident k r.key) (r.expr b f) r.entry

def key (b : Bounds) (f : SFn) := b.owner ++ "::" ++ f.name.text

def resolved (b : Bounds) (f : SFn) : ResolvedFn := (f,0,key b f)

def context (st : Check.St) (b : Bounds) (f : SFn) : Cx :=
  { st, unit := 0, fn := f.name.text, key := key b f, stack := [f.name.text] }

structure Found (st : Check.St) (b : Bounds) (r : Ref) (f : SFn) : Prop where
  lookup : st.resAt.get? (0,r.ref.lo,r.ref.hi) = some (.fn (key b f))
  decl : st.fnDefs.get? (key b f) = some (f,0)

structure Property where
  header : Header
  recv : Span
  arg : Span
  ty : Span
  param : Span
  body : Relation
  site : Ref
  list : Span

def Property.fn (e : Property) (b : Bounds) : SFn :=
  ⟨false,.fn,e.header.name,some ⟨.move,e.recv⟩,
    [.mk (ident e.body.param e.arg) (named b.owner e.ty) e.param],named "Bool" e.header.ret,
    .mk [] (e.body.expr b) e.header.body,e.header.whole,[]⟩

def Property.ref (e : Property) (b : Bounds) := e.site.expr b (e.fn b)

def Property.entry (e : Property) (b : Bounds) : _root_.Surface.ModelEntry :=
  .set (ident "step_properties" e.site.key) (.mk (.seq [e.ref b]) e.list) e.site.entry

def Property.cx (e : Property) (st : Check.St) (b : Bounds) : Cx :=
  ({ context st b (e.fn b) with self := some "self" } : Cx).bindVar e.body.param "next"

structure Plan where
  bounds : Bounds
  start : Header
  init : InitSites
  move : Header
  recv : Span
  next : Tick
  firstRef : Ref
  nextRef : Ref
  edge : Option Property

def Plan.initFn (p : Plan) : SFn :=
  ⟨false,.action,p.start.name,none,[],named p.bounds.owner p.start.ret,
    .mk [] (p.init.expr p.bounds) p.start.body,p.start.whole,[]⟩

def Plan.nextFn (p : Plan) : SFn :=
  ⟨false,.action,p.move.name,some ⟨.move,p.recv⟩,[],named p.bounds.owner p.move.ret,
    .mk [] (p.next.expr p.bounds) p.move.body,p.move.whole,[]⟩

def Plan.entries (p : Plan) : List _root_.Surface.ModelEntry :=
  p.firstRef.action "init" p.bounds p.initFn :: p.nextRef.action "next" p.bounds p.nextFn ::
    p.edge.toList.map (·.entry p.bounds)

def Plan.schema (p : Plan) (owner field ty slot whole : Span) : StructItem :=
  let b := p.bounds
  ⟨ident b.owner owner,[],[⟨ident b.field field,
    .mk (.range (lit b.lo b.lower) (lit b.hi b.upper) true) ty,slot⟩],[],whole⟩

structure Selected (g : _root_.Surface.Graph) (name : String) (p : Plan) : Prop where
  listed : name ∈ g.models
  entry : ∃ f : SourceFile, g.files.head? = some f ∧
    (∃ n sp, .model ⟨ident name n,none,p.entries,sp⟩ ∈ f.ast.items) ∧
    (∃ o x ty slot sp, .struct (p.schema o x ty slot sp) ∈ f.ast.items) ∧
    ∃ impl : ImplItem, .impl impl ∈ f.ast.items ∧ impl.ty.text = p.bounds.owner ∧
      p.initFn ∈ impl.items ∧ p.nextFn ∈ impl.items ∧
      ∀ e ∈ p.edge, e.fn p.bounds ∈ impl.items

structure Tables (p : Plan) (st : Check.St) (id : Nat) : Prop where
  entries : st.model.entries = p.entries
  effects : st.effects = []
  layout : Layout st p.bounds id
  init : Found st p.bounds p.firstRef p.initFn
  next : Found st p.bounds p.nextRef p.nextFn
  first : InitReads (context st p.bounds p.initFn) id p.init
  move : TickReads st p.bounds id p.next
  edge : ∀ e ∈ p.edge, Found st p.bounds e.site (e.fn p.bounds) ∧
    RelationReads (e.cx st p.bounds) p.bounds id e.body

variable {p : Plan} {st : Check.St} {id : Nat} {e : Property} {b : Bounds}

theorem refHit (h : Found st b e.site (e.fn b)) :
    refFn st (e.ref b) = .ok (resolved b (e.fn b)) := by
  simp only [refFn,Property.ref,Ref.expr,refPath,Bind.bind,Except.bind,pure,Except.pure,
    pathKey,h.lookup,h.decl]
  rfl

theorem edgeHit (h : Layout st b id) (f : Found st b e.site (e.fn b))
    (r : RelationReads (e.cx st b) b id e.body) :
    stepPred st .int (e.ref b) = .ok (binary b) := by
  have hit := relation (cx := e.cx st b) h rfl rfl (by simp [Property.cx,Cx.bindVar]) r
  simp only [stepPred,stepPredIn,refHit f,Bind.bind,Except.bind,stepPredFn,resolved,
    Property.fn,Option.isNone_some,Bool.false_eq_true,↓reduceIte,ident]
  simp only [Property.cx,context,Property.fn,Δ,Pipeline.Model.stepTy] at hit
  exact hit

def Plan.initializer (p : Plan) := first p.bounds (p.start.name.text ++ "." ++ p.bounds.field)
def Plan.successor (p : Plan) : Step .int := Ta.ret (tick p.bounds)

private theorem initBlock {f : SFn} {body : SExpr} {sp : Span}
    (shape : f.body = .mk [] body sp) :
    stepActOf st .int (resolved b f) Closed false =
      trBlockA 1000 .empty Closed (context st b f) _ (Alg.act .empty .int)
        (Out.top .int) [] body := by
  unfold stepActOf stepIn
  generalize (1000 : Nat) = fuel
  simp only [resolved,shape,Steps.act,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
    Bind.bind,Except.bind,context]

theorem Tables.actions (h : Tables p st id) :
    stepActOf st .int (resolved p.bounds p.initFn) Closed false = .ok p.initializer ∧
    stepActOf st .int (resolved p.bounds p.nextFn) Γ true = .ok p.successor := by
  have start : p.initFn.body = .mk [] (p.init.expr p.bounds) p.start.body := rfl
  have move : p.nextFn.body = .mk [] (p.next.expr p.bounds) p.move.body := rfl
  let cx : Cx := { context st p.bounds p.nextFn with self := some "self" }
  have recv : (context st p.bounds p.nextFn).checkedState p.nextFn = .ok cx := by
    simp only [Cx.checkedState,context,h.effects]; rfl
  constructor
  · rw [initBlock start]
    exact initial (cx := context st p.bounds p.initFn) h.layout rfl h.first
  · rw [resolved,Fragment.Preservation.ChoiceBridge.stepActOf_receiver_block .int Γ recv move]
    exact successor (cx := cx) h.layout rfl rfl h.move

end Pipeline.Surface.Tr.RangeState
