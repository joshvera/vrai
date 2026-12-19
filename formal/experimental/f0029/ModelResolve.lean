import ModelSource

namespace F0029.Machine
open Surface

structure Helper where
  key : String
  params : List (String × Shape)
  body : Step

structure Function where
  key : String
  params : List (String × Shape)
  result : Shape
  body : Term

structure Program where
  owner : String
  state : Shape
  init : Step
  next : Step
  helpers : List Helper
  functions : List Function
  predicates : List (String × Term)
  generated : Option Term

/-- Injection into a declaration-ordered sum. A nullary constructor
uses false for its unit. A named payload is checked before injection. -/
structure Tag where
  name : String
  field : Option String
  arg : Shape
  inject : Term → Term
  positional : List Shape := []
  owner : String := ""
  side : Option Bool := none

def alternatives : List Tag → Option (Shape × List Tag)
  | [] => none
  | [a] => some (a.arg,[a])
  | a :: b :: rest => do
    let (t,ts) ← alternatives (b :: rest)
    let head := {a with inject := Term.inl t}
    let tail := ts.map fun tag => {tag with inject := Term.inr a.arg ∘ tag.inject}
    return (.sum a.arg t,head :: tail)

structure Family where
  graph : Graph
  owner : String
  member : String
  index : Nat

/- Resolve names and positions independently of the evidence checker.
Leading atom domains, variant declarations and a nonempty record, possibly
nested in a single field, with one non-generic inherent implementation. -/
structure Layout where
  atom : String
  variants : List (String × Shape)
  owner : String
  outer : Option (String × String)
  tags : List (String × Tag)
  fields : List String
  more : List (String × Nat) := []
  columns : List (String × Shape) := []
  functions : List Function := []
  tests : List (String × Term) := []
  family : Option Family := none
  -- Only declarations known to be scalar are eligible for a whole
  -- raw subtree. Model binders still use ordinary structural selection.
  scalarParams : List Param := []

def Layout.inCallable (l : Layout) (ps : List Param) : Layout :=
  {l with scalarParams := ps.filter fun | .mk _ t _ => (Raw.Provider.scalar t).isSome}

def Layout.shadow (l : Layout) (xs : List String) : Layout :=
  {l with scalarParams := l.scalarParams.filter fun | .mk x _ _ => !xs.contains x.text}

def Layout.scalarNames (l : Layout) : List String :=
  l.scalarParams.map fun | .mk x _ _ => x.text

def bare : TypeExpr → Option String
  | .mk (.path ⟨[id],_⟩ []) _ => some id.text
  | _ => none

def distinct (xs : List String) : Bool :=
  xs.all (!·.isEmpty) && decide xs.Nodup

def atomShape (atom : String) (more : List (String × Nat)) (key : String) : Option Shape :=
  if key == atom then some .atom
  else if (more.lookup key).isSome then some (.named key .atom)
  else none

def scalar (l : Layout) (t : TypeExpr) : Option Shape := do
  let id ← bare t
  if id == "Int" then return .int
  if id == "Bool" then return .bool
  atomShape l.atom l.more id <|> l.variants.lookup id

def column (l : Layout) : TypeExpr → Option Shape
  | .mk (.path ⟨[m],_⟩ [v]) _ => do
    if m.text == "Option" then return .sum .bool (← column l v)
    guard (m.text == "Set")
    return .set (← column l v)
  | .mk (.path ⟨[m],_⟩ [k,v]) _ => do
    guard (m.text == "Map")
    return .map (← atomShape l.atom l.more (← bare k)) (← column l v)
  | t => scalar l t

def fieldShape (l : Layout) : TypeExpr → Option Shape
  | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ => do
    guard (lo ≤ hi)
    return .int
  | t => column l t

def pack (pair : α → α → α) : List α → Option α
  | [] => none
  | [a] => some a
  | a :: b :: rest => do return pair a (← pack pair (b :: rest))

def project (field : String) (root : Term) : List String → Option Term
  | [] => none
  | [x] => if field == x then some root else none
  | x :: y :: rest =>
    if field == x then some (.left root) else project field (.right root) (y :: rest)

def variableName (l : Layout) (x : String) : Bool :=
  x != "self" && x != "None" && x != "Some" && !x.startsWith "#" && !x.isEmpty && (l.tags.lookup x).isNone

def binder (l : Layout) : Binder → Option (String × Term)
  | .mk (.mk (.path ⟨[x],_⟩) _) (.type t) _ => do
    guard (variableName l x.text)
    let a ← bare t
    if a == l.atom then return (x.text,.primary)
    return (x.text,.carrier a (← l.more.lookup a))
  | _ => none

def element : Option Shape → Option Shape
  | some (.map _ v) | some (.sum .bool v) => some v
  | _ => none

def hint (l : Layout) : Expr → Option Shape
  | .mk (.field (.mk .selfValue _) f) _ => l.columns.lookup f.text
  | .mk (.index e _) _ => element (hint l e)
  | _ => none

/-- Closed variant names and single-field constructors. A pun must
resolve to a local. The payload annotation comes from the declaration. -/
def literal (l : Layout) (locals : List String) : Expr → Option Term
  | e@(.mk (.path ⟨[x],_⟩) _) => do
    if locals.contains x.text then return .piece (.inline e)
    let c ← l.tags.lookup x.text
    guard (c.field.isNone && c.positional.isEmpty)
    return c.inject (.flag false)
  | .mk (.struct ⟨[x],_⟩ [] [(k,value)] none) _ => do
    let c ← l.tags.lookup x.text
    guard (c.field == some k.text && c.positional.isEmpty)
    let v ← match value with
      | none => do
        guard (locals.contains k.text)
        some (.piece (.inline (Raw.path k k.span k.span)))
      | some e@(.mk (.bool _) _) | some e@(.mk (.int _) _) => some (.piece (.inline e))
      | some e@(.mk (.path ⟨[y],_⟩) _) => do
        guard (locals.contains y.text)
        some (.piece (.inline e))
      | _ => none
    return c.inject (.ascribe c.arg v)
  | _ => none

def nonemptySet (head : Term) : List Term → Term
  | [] => .singleton head
  | x :: xs => .insert head (nonemptySet x xs)

/-- Select by file, declaration and member before binding any actual.
The provider reads the signature, substitutes T and proves the origin. -/
def target (l : Layout) (owner member : Ident) (arg : TypeExpr) : Option Target := do
  let f ← l.family
  guard (owner.text == f.owner && member.text == f.member)
  let q : Raw.Provider.Instance :=
    { unit := 0, file := f.graph.entry, item := f.index, owner := owner.text,
      member := 0, name := member.text, argument := arg }
  match h : Raw.Provider.prepare (Raw.Provider.specialize f.graph) q with
  | none => none
  | some c => some ⟨f.graph,q,c,Raw.Provider.prepare_iff.mp h⟩

def bindInstance (l : Layout) (t : Target) (args : List Term) (want : Option Shape) : Option Term := do
  guard (args.length == t.context.body.params.length)
  let stages ← (t.context.body.params.zip args).mapM fun
    | (.mk x ty _,a) => do
      guard (variableName l x.text)
      let k ← Raw.Provider.scalar ty
      return (x.text, Term.ascribe (ofScalar k) a)
  let body := Term.piece (.instanceBody t)
  let body := if want == some .int && t.context.dst == .nat then Term.widen body else body
  let useArgs := stages.foldr (fun (x,_) b => Term.bind x (.name ("#arg." ++ x)) b) body
  return stages.foldr (fun (x,a) b => Term.bind ("#arg." ++ x) a b) useArgs

-- This is a grammar partition, never a fallback after a type failure.
-- A model-only child (e.g. a map or field) needs structural composition.
def shared (l : Layout) (xs : List String) : Expr → Bool
  | .mk (.path ⟨[x],_⟩) _ => xs.contains x.text
  | .mk (.int _) _ | .mk (.bool _) _ | .mk (.unary .neg (.mk (.int _) _)) _
  | .mk (.seq []) _ | .mk (.seq [.mk (.int _) _]) _ => true
  | .mk (.block (.mk [] e _)) _ => shared l xs e
  | .mk (.block (.mk [.let_ (.mk (.path ⟨[x],_⟩) _) none a _] b _)) _ =>
    variableName l x.text && shared l xs a && shared l (x.text :: xs) b
  | .mk (.if_ g (.mk [] a _) (some b)) _ =>
    shared l xs g && shared l xs a && shared l xs b
  | _ => false

-- Look at result arms, never at the guard. A scalar destination,
-- a scalar formal, a literal or a sequence rules out a nominal result.
-- A let-bound name can then participate even without a declared type.
-- A choice of unclassified names alone stays in the model language.
def sharedResult (scalars : List String) : Expr → Bool
  | .mk (.path ⟨[x],_⟩) _ => scalars.contains x.text
  | .mk (.if_ _ (.mk [] a _) (some b)) _ => sharedResult scalars a || sharedResult scalars b
  | .mk (.block (.mk [] e _)) _ => sharedResult scalars e
  | .mk (.block (.mk [.let_ (.mk (.path ⟨[x],_⟩) _) none _ _] b _)) _ =>
    sharedResult (x.text :: scalars) b
  | .mk (.int _) _ | .mk (.bool _) _ | .mk (.unary .neg _) _ | .mk (.seq _) _ => true
  | _ => false

mutual
/-- Resolve a helper in the callee's scope, before inserting it into
the caller. Never let a free name accidentally capture the dispatcher. -/
def expression (l : Layout) (receiver : Bool) (locals : List String) (want : Option Shape) :
    Expr → Option Term
  | e@(.mk (.bool _) _) | e@(.mk (.int _) _) | e@(.mk (.unary .neg _) _)
  | e@(.mk (.block _) _) | e@(.mk (.seq _) _) => do
    guard (shared l locals e)
    return .piece (.inline e)
  | e@(.mk (.path ⟨[x],_⟩) _) => do
    if x.text == "None" then
      let some (.sum .bool t) := want | none
      return .inl t (.flag false)
    literal l locals e
  | e@(.mk (.struct ..) _) => literal l locals e
  | .mk (.unary .not e) _ => do return .negate (← expression l receiver locals none e)
  | .mk (.set []) _ => do
    let some (.set t) := want | none
    return .emptySet t
  | .mk (.set (x :: xs)) _ => do
    return nonemptySet (← literal l locals x) (← xs.mapM (literal l locals))
  | .mk (.method (.mk .selfValue _) m []) _ => do
    guard receiver
    l.tests.lookup m.text
  | .mk (.field (.mk (.field (.mk .selfValue _) parent) _) f) _ => do
    guard (receiver && l.outer.map Prod.fst == some parent.text)
    project f.text (.name "self") l.fields
  | .mk (.field (.mk .selfValue _) f) _ => do
    guard (receiver && l.outer.isNone)
    project f.text (.name "self") l.fields
  | .mk (.binary .lt x y) _ => do
    return .lt (← expression l receiver locals (some .int) x)
      (← expression l receiver locals (some .int) y)
  | .mk (.binary op x y) _ => do
    let a ← expression l receiver locals (hint l y) x
    let b ← expression l receiver locals (hint l x) y
    match op with
    | .add => return .add a b
    | .sub => match hint l x with
      | some (.set _) => return .diff a b
      | _ => return .sub a b
    | .eq => return .eq a b
    | .ne => return .negate (.eq a b)
    | .in_ => return .member a b
    | .union => return .union a b
    | .intersect => return .inter a b
    | .and => return .conj a b
    | .or => return .disj a b
    | .implies => return .implies a b
    | _ => none
  | .mk (.index t k) _ => do
    return .index (← expression l receiver locals none t) (← expression l receiver locals none k)
  | .mk (.method t m []) _ => do
    let v ← expression l receiver locals none t
    if m.text == "is_empty" then return .eq (.card v) (.int 0)
    guard (m.text == "len")
    return .len v
  | .mk (.method t m [.mk none k,.mk none v]) _ => do
    guard (m.text == "update")
    return .update (← expression l receiver locals none t) (← expression l receiver locals none k)
      (← expression l receiver locals (element (hint l t)) v)
  | .mk (.quant .all [.mk (.mk (.path ⟨[x],_⟩) _) (.in_ d) _] (.mk [] e _)) _ => do
    guard (variableName l x.text)
    return .all x.text (← expression l receiver locals none d)
      (← expression (l.shadow [x.text]) receiver (x.text :: locals) none e)
  | .mk (.quant .all bs (.mk [] e _)) _ => do
    let ds ← bs.mapM (binder l)
    let xs := ds.map Prod.fst
    guard (!xs.isEmpty && distinct xs)
    return ds.foldr (fun (x,d) b => Term.all x d b) (← expression (l.shadow xs) receiver (xs ++ locals) none e)
  | .mk (.mapOf (.mk (.path ⟨[k],_⟩) _) e [b]) _ => do
    let (x,d) ← binder l b
    guard (k.text == x)
    return .tabulate x d (← expression (l.shadow [x]) receiver (x :: locals) (element want) e)
  | e@(.mk (.if_ cond (.mk [] yes _) (some (.mk (.block (.mk [] no _)) _))) _) => do
    if shared l locals e && ((want.bind Shape.scalar?).isSome || sharedResult l.scalarNames e) then
      return .piece (.inline e)
    return .select (← expression l receiver locals none cond) (← expression l receiver locals want yes)
      (← expression l receiver locals want no)
  | e@(.mk (.if_ ..) _) => do
    guard (shared l locals e)
    return .piece (.inline e)
  | .mk (.call (.mk (.genericPath ⟨[owner],_⟩ [ty] (some member)) _) args) _ => do
    let t ← target l owner member ty
    bindInstance l t (← actuals l receiver locals args t.context.body.params) want
  | .mk (.call (.mk (.path ⟨[id],_⟩) _) []) _ => do
    let f ← l.functions.find? (·.key == id.text)
    guard f.params.isEmpty
    return .ascribe f.result f.body
  | .mk (.call (.mk (.path ⟨[id],_⟩) _) [.mk none a]) _ => do
    if id.text == "Some" then
      return .inr .bool (← expression l receiver locals (element want) a)
    if let some c := l.tags.lookup id.text then
      let [t] := c.positional | none
      return c.inject (.ascribe t (← expression l receiver locals (some t) a))
    let f ← l.functions.find? (·.key == id.text)
    let [(x,t)] := f.params | none
    return .bind x (.ascribe t (← expression l receiver locals (some t) a)) (.ascribe f.result f.body)
  | .mk (.call (.mk (.path ⟨[id],_⟩) _) [.mk none a,.mk none b]) _ => do
    let c ← l.tags.lookup id.text
    let [t,u] := c.positional | none
    return c.inject (.ascribe c.arg (.join (← expression l receiver locals (some t) a)
      (← expression l receiver locals (some u) b)))
  | .mk (.match_ e [.mk (.mk (.positional ⟨[s],_⟩ [.mk (.path ⟨[x],_⟩) _]) _) a _,
      .mk (.mk (.path ⟨[n],_⟩) _) b _]) _ => do
    guard (s.text == "Some" && n.text == "None" && variableName l x.text)
    return .casesOnSum (← expression l receiver locals none e) "#none"
      (← expression l receiver locals want b) x.text (← expression (l.shadow [x.text]) receiver (x.text :: locals) want a)
  | _ => none

def actuals (l : Layout) (receiver : Bool) (xs : List String) :
    List Arg → List Param → Option (List Term)
  | [], [] => some []
  | .mk none e :: rest, .mk _ ty _ :: ps => do
    let dst ← Raw.Provider.scalar ty
    let a ← if shared l l.scalarNames e then do
        match h : Raw.Provider.scope l.scalarParams with
        | some env => some (Term.piece (.argument ⟨e,dst,l.scalarParams,env,Raw.Provider.scope_iff.mp h⟩))
        | none => none
      else expression l receiver xs (some (ofScalar dst)) e
    return a :: (← actuals l receiver xs rest ps)
  | _, _ => none
end

def assignments (l : Layout) (receiver : Bool) (locals : List String)
    (fields : List (Ident × Option Expr)) : Option Step := do
  let names := fields.map (·.1.text)
  guard (distinct names && names.all l.fields.contains)
  let values ← l.fields.mapM fun name => do
    match fields.find? (·.1.text == name) with
    | some (_, some e) => expression l receiver locals (l.columns.lookup name) e
    | some (id, none) =>
      guard (locals.contains name)
      return .piece (.inline (Raw.path id id.span id.span))
    | none =>
      guard receiver
      project name (.name "self") l.fields
  return .give (← pack Term.join values)

def record (l : Layout) (receiver : Bool) (locals : List String) : Expr → Option Step
  | .mk (.struct ⟨[id],_⟩ [] fields base) _ => do
    match base, receiver with
    | none, false => guard (id.text == l.owner)
    | some (.mk .selfValue _), true => guard (id.text == "Self")
    | _, _ => none
    match l.outer with
    | none => assignments l receiver locals fields
    | some (wrapper,inner) =>
      let [(f, some (.mk (.struct ⟨[r],_⟩ [] fs parent) _))] := fields | none
      guard (f.text == wrapper && r.text == inner)
      match parent, receiver with
      | none, false => pure ()
      | some (.mk (.field (.mk .selfValue _) x) _), true => guard (x.text == wrapper)
      | _, _ => none
      assignments l receiver locals fs
  | _ => none

def introduce (l : Layout) (locals : List String) (b : Binder) :
    Option (String × (Step → Step)) := do
  match b with
  | .mk (.mk (.path ⟨[x],_⟩) _) (.in_ (.mk (.range lo@(.mk (.int a) _) hi@(.mk (.int z) _) true) _)) _ =>
    guard (variableName l x.text && !locals.contains x.text && decide (a ≤ z))
    return (x.text,Step.over x.text (.range (.piece (.inline lo)) (.piece (.inline hi))))
  | _ =>
    let (x,d) ← binder l b
    guard (!locals.contains x)
    return (x, Step.over x d)

def bindings (l : Layout) (locals : List String) (body : List String → Option Step) :
    List Binder → Option Step
  | [] => body locals
  | b :: bs => do
    let (x,wrap) ← introduce l locals b
    return wrap (← bindings l (x :: locals) body bs)

def construct (l : Layout) (receiver : Bool) (xs : List String) : Expr → Option Step
  | .mk (.any (b :: bs) (.block (.mk [] e _))) _ =>
    bindings l xs (fun locals => record l receiver locals e) (b :: bs)
  | e => record l receiver xs e

def parameters (l : Layout) (ps : List Param) : Option (List (String × Shape)) := do
  let pairs ← ps.mapM fun
    | .mk x t _ => do
      guard (variableName l x.text)
      return (x.text, ← column l t)
  guard (distinct (pairs.map Prod.fst))
  return pairs

def global (l : Layout) (f : FnItem) : Option Function := do
  guard (f.kind == .fn && f.typeParams.isEmpty && !f.isSpec && f.selfParam.isNone &&
    variableName l f.name.text)
  let ps ← parameters l f.params
  let t ← column l f.ret
  let .mk [] e _ := f.body | none
  return ⟨f.name.text,ps,t,← expression (l.inCallable f.params) false (ps.map Prod.fst) (some t) e⟩

/-- Evaluate actuals in the caller before introducing any callee formal.
Synthetic names belong to a reserved namespace unreachable by locals. -/
def invoke (l : Layout) (hs : List Helper) (locals : List String)
    (key : String) (args : List Arg) : Option Step := do
  let h ← hs.find? (·.key == key)
  guard (args.length == h.params.length)
  let values ← (h.params.zip args).mapM fun
    | ((x,t),.mk none a) => do return (x,t,← expression l true locals (some t) a)
    | _ => none
  let bind := values.foldr (fun (x,t,_) b => Step.call key x t (.name ("#arg." ++ x)) b) h.body
  return values.foldr (fun (x,t,e) b => Step.call key ("#arg." ++ x) t e b) bind

def simpleResult (l : Layout) (xs : List String) (e : Expr) : Option Term := do
  let .give v ← record l true xs e | none
  return v

def resultTerm (l : Layout) (xs : List String) : Expr → Option Term
  | .mk (.if_ c (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ => do
    return .select (← expression l true xs none c) (← simpleResult l xs a) (← simpleResult l xs b)
  | e => simpleResult l xs e

/-- Lower a refutable Some(C(args)) binding to a guard and a total result
on the two alternatives. A mismatch disables the branch. -/
def requiredPattern (l : Layout) (xs : List String) (p : Pattern) (rhs tail : Expr) : Option Step := do
  let .mk (.positional ⟨[s],_⟩ [.mk (.positional ⟨[id],_⟩ args) _]) _ := p | none
  guard (s.text == "Some")
  let c ← l.tags.lookup id.text
  let right ← c.side
  let names ← args.mapM fun
    | .mk (.path ⟨[x],_⟩) _ => do
      guard (variableName l x.text && !xs.contains x.text)
      some x.text
    | _ => none
  guard (distinct names && !names.isEmpty && names.length == c.positional.length)
  let terms ← names.mapM fun x => do return (x,← project x (.name "#payload") names)
  let v ← expression l true xs none rhs
  let body ← resultTerm l (names ++ xs) tail
  let bound := terms.foldr (fun (x,e) b => Term.bind x e b) body
  let choose := fun yes no =>
    let tag := Term.unbrand c.owner (.name "#option")
    let inner := if right then Term.casesOnSum tag "#skip" no "#payload" yes
                 else Term.casesOnSum tag "#payload" yes "#skip" no
    Term.casesOnSum v "#none" no "#option" inner
  return .require (choose (.flag true) (.flag false)) (.give (choose bound (.name "self")))

def actionResult (l : Layout) (hs : List Helper) (xs : List String) : Expr → Option Step
  | .mk (.method (.mk .selfValue _) key args) _ => invoke l hs xs key.text args
  | e => construct l true xs e

def guarded (l : Layout) (hs : List Helper) (xs : List String) : Block → Option Step
  | .mk [.require test _] tail _ => do
    return .require (← expression l true xs none test) (← actionResult l hs xs tail)
  | .mk [.require test _,.requireLet p e _] tail _ => do
    return .require (← expression l true xs none test) (← requiredPattern l xs p e tail)
  | .mk [.require test _,.let_ (.mk (.path ⟨[x],_⟩) _) none e _] tail _ => do
    guard (variableName l x.text && !xs.contains x.text)
    let v ← expression l true xs none e
    let out ← resultTerm l (x.text :: xs) tail
    return .require (← expression l true xs none test) (.give (.bind x.text v out))
  | _ => none

def choices (l : Layout) (hs : List Helper) (xs : List String) : Block → Option Step
  | .mk [] (.mk (.any [] (.arms [.mk (.block a) _,.mk (.block b) _])) _) _ => do
    return .either (← guarded l hs xs a) (← guarded l hs xs b)
  | .mk [] e _ => construct l true xs e
  | b => guarded l hs xs b

def helper (l : Layout) (hs : List Helper) (f : FnItem) : Option Helper := do
  guard (f.kind == .action && bare f.ret == some l.owner)
  let ps ← parameters l f.params
  return ⟨f.name.text,ps,← choices (l.inCallable f.params) hs (ps.map Prod.fst) f.body⟩

def predicate (l : Layout) (f : FnItem) : Option (String × Term) := do
  guard (f.kind == .fn && bare f.ret == some "Bool" && f.params.isEmpty)
  let .mk [] e _ := f.body | none
  return (f.name.text, ← expression l true [] none e)

mutual
def dispatch (l : Layout) (hs : List Helper) (xs : List String) : Expr → Option Step
  | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _) (.in_ d) _] (.block (.mk [] body _))) _ => do
    guard (variableName l x.text && !xs.contains x.text)
    return .over x.text (← expression l true xs none d) (← dispatch l hs (x.text :: xs) body)
  | .mk (.any (b :: bs) (.block (.mk [] body _))) _ => do
    let ds ← (b :: bs).mapM (binder l)
    let keys := ds.map Prod.fst
    guard (distinct (keys ++ xs))
    let v ← dispatch l hs (keys ++ xs) body
    return ds.foldr (fun (x,d) a => Step.over x d a) v
  | .mk (.any [] (.arms arms)) _ => do
    pack Step.either (← dispatchArms l hs xs arms)
  | .mk (.method (.mk .selfValue _) key args) _ => invoke l hs xs key.text args
  | _ => none

def dispatchArms (l : Layout) (hs : List Helper) (xs : List String) : List Expr → Option (List Step)
  | [] => some []
  | a :: rest => do return (← dispatch l hs xs a) :: (← dispatchArms l hs xs rest)
end

def declarations (l : Layout) (state : Shape) (generated : Option Term)
    (fs : List FnItem) (h : Frame.Header) : Option Program := do
  guard (distinct (fs.map (·.name.text)) && h.init.owner.text == l.owner &&
    h.next.owner.text == l.owner && h.init.member.text != h.next.member.text)
  guard (fs.all fun f => !f.isSpec && f.typeParams.isEmpty &&
    (if f.name.text == h.init.member.text then f.selfParam.isNone
     else (f.selfParam.map (·.mode)) == some .move))
  let i ← fs.find? (·.name.text == h.init.member.text)
  let n ← fs.find? (·.name.text == h.next.member.text)
  guard ([i,n].all fun f => f.kind == .action && f.params.isEmpty && bare f.ret == some l.owner)
  let .mk [] e _ := i.body | none
  let init ← construct l false [] e
  let .mk [] next _ := n.body | none
  let rest := fs.filter fun f => f.name.text != i.name.text && f.name.text != n.name.text
  let predicates ← (rest.filter (·.kind == .fn)).mapM (predicate l)
  let helpers ← (rest.filter (·.kind == .action)).foldlM (fun hs f => do
    return hs ++ [← helper {l with tests := predicates} hs f]) []
  return ⟨l.owner,state,init,← dispatch l helpers [] next,helpers,l.functions,predicates,generated⟩

def generatedCheck (l : Layout) (fields : List FieldDecl) : Option (Option Term) := do
  let tests ← fields.mapM fun f => do
    match f.ty with
    | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ =>
      let v ← project f.name.text (.name "self") l.fields
      return some (Term.member v (.range (.int lo) (.int hi)))
    | _ => return none
  return pack Term.conj (tests.filterMap id)

def tag (atom : String) (more : List (String × Nat)) (c : CtorDecl) : Option Tag := do
  match c.payload with
  | .none => return {name := c.name.text, field := none, arg := .bool, inject := id}
  | .positional args =>
    guard (1 ≤ args.length && args.length ≤ 2)
    let ts ← args.mapM fun a => do atomShape atom more (← bare a)
    return {name := c.name.text, field := none, arg := ← pack Shape.pair ts, inject := id, positional := ts}
  | .named [f] =>
    guard (!f.name.text.isEmpty)
    let ty ← bare f.ty
    guard (ty == "Bool" || ty == atom)
    return { name := c.name.text, field := some f.name.text,
             arg := if ty == atom then .atom else .bool, inject := id }
  | _ => none

structure Variants where
  types : List (String × Shape)
  tags : List (String × Tag)
  rest : List Item

def variants (atom : String) (domains : List (String × Nat)) : List Item → Option Variants
  | .type ⟨v,[],.variant ctors,_⟩ :: rest => do
    guard (ctors.length >= 2)
    let (t,tags) ← alternatives (← ctors.mapM (tag atom domains))
    let more ← variants atom domains rest
    let constructors := tags.zipIdx.map fun (c,i) =>
      let side := if tags.length == 2 then some (i == 1) else none
      (c.name,{c with owner := v.text, side := side, inject := Term.brand v.text ∘ c.inject})
    return ⟨(v.text,.named v.text t) :: more.types,constructors ++ more.tags,more.rest⟩
  | xs => some ⟨[],[],xs⟩

def extraDomains : List Frame.Domain → List Item → Option (List Item)
  | [], items => some items
  | d :: ds, .type ⟨a,[],.atoms,_⟩ :: items => do
    guard (a.text == d.name.text && !d.labels.isEmpty && distinct (d.labels.map (·.text)))
    extraDomains ds items
  | _,_ => none

def resolve (g : Graph) (h : Frame.Header) : Option Program := do
  let [file] := g.files | none
  let .type ⟨a,[],.atoms,_⟩ :: items := file.ast.items | none
  let items ← extraDomains h.more items
  let moreDomains := h.more.map fun d => (d.name.text,d.labels.length)
  guard (a.text == h.carrier.text && !h.labels.isEmpty && distinct (h.labels.map (·.text)))
  let ⟨types,tags,items⟩ ← variants a.text moreDomains items
  guard (distinct (["self","Some","None"] ++ tags.map Prod.fst))
  let (family,items) ← match items with
    | .struct ⟨id,[binder],[field],[],_⟩ :: .impl d :: tail => do
      let [method] := d.items | none
      let [x] := d.typeParams | none
      guard (id.text == d.ty.text && !method.isSpec && !method.name.text.isEmpty &&
        !field.name.text.isEmpty && !binder.text.isEmpty && bare field.ty == some binder.text &&
        d.tyArgs.map bare == [some x.text] && d.bounds.isEmpty && d.traitPath.isNone &&
        d.traitArgs.isEmpty && method.kind == .fn && method.selfParam.isNone &&
        method.typeParams.isEmpty && bare method.ret == some x.text && (Raw.Provider.scalar method.ret).isNone)
      let f : Family := ⟨g,id.text,method.name.text,h.more.length + types.length + 2⟩
      some (some f,tail)
    | rest => some (none,rest)
  let .struct ⟨s,[],fields,[],_⟩ :: rest := items | none
  let (outer,stateName,rest) ← match rest with
    | .struct ⟨r,[],[f],[],_⟩ :: tail => do
      guard (bare f.ty == some s.text && !f.name.text.isEmpty)
      some (some (f.name.text,s.text),r.text,tail)
    | _ => some (none,s.text,rest)
  let (functions,rest) := match rest with
    | .fn f :: tail => ([f],tail)
    | tail => ([],tail)
  let .impl ⟨[],[],none,[],owner,[],fs,_⟩ :: more := rest | none
  guard (owner.text == stateName && more.all fun | .model _ => true | _ => false)
  guard (distinct ([a.text,stateName,"Self","Bool","Int","Map","Set"] ++
    ["Option","Nat"] ++ (family.map Family.owner).toList ++ moreDomains.map Prod.fst ++ types.map Prod.fst ++ (outer.map Prod.snd).toList))
  let l : Layout := {atom := a.text, variants := types, owner := stateName, outer := outer,
                     tags := tags, fields := fields.map (·.name.text), more := moreDomains, family := family}
  guard (distinct l.fields)
  let columns ← fields.mapM (fun f => fieldShape l f.ty)
  let state ← pack Shape.pair columns
  let generated ← generatedCheck l fields
  -- An omitted invariant list can request deadlock freedom alone.
  -- A present empty list cannot silently replace a named request.
  guard (generated.isSome || !h.invs.isEmpty || (h.deadlock && match h.tail with
    | .plain => true | _ => false))
  let gs ← functions.mapM (global l)
  declarations {l with columns := l.fields.zip columns, functions := gs} state generated fs h

end F0029.Machine
