import ModelSource
import ModelInputs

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
  constants : List Function := []
  methods : List Function := []
  ranges : List (String × Term) := []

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
  methods : List Function := []
  constants : List Function := []
  ranges : List (String × Term) := []
  labels : List (String × Term) := []
  hints : List (String × Shape) := []
  stateLocals : List String := []
  records : List (String × List (String × Shape)) := []
  payloadChecks : List (String × Term) := []
  tests : List (String × Term) := []
  family : Option Family := none
  -- Only declarations known to be scalar are eligible for a whole
  -- raw subtree. Model binders still use ordinary structural selection.
  scalarParams : List Param := []

def Layout.inCallable (l : Layout) (ps : List Param) : Layout :=
  {l with scalarParams := ps.filter fun | .mk _ t _ => (Raw.Provider.scalar t).isSome}

def Layout.shadow (l : Layout) (xs : List String) : Layout :=
  {l with stateLocals := l.stateLocals.filter (!xs.contains ·),
          hints := l.hints.filter (fun (x,_) => !xs.contains x),
          scalarParams := l.scalarParams.filter fun | .mk x _ _ => !xs.contains x.text}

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
  if (l.ranges.lookup id).isSome then return .int
  if id == "Int" then return .int
  if id == "Bool" then return .bool
  atomShape l.atom l.more id <|> l.variants.lookup id

def column (l : Layout) : TypeExpr → Option Shape
  | .mk (.tuple [x,y]) _ => do return .pair (← column l x) (← column l y)
  | .mk (.tuple [x,y,z]) _ => do
    -- Preserve arity until lowering. A nested pair has the same core representation.
    return .named "#triple" (.pair (← column l x) (.pair (← column l y) (← column l z)))
  | .mk (.range ..) _ => some .int
  | .mk (.path ⟨[m],_⟩ [v]) _ => do
    if m.text == "Seq" then return .seq (← column l v)
    if m.text == "Option" then return .sum .bool (← column l v)
    guard (m.text == "Set")
    return .set (← column l v)
  | .mk (.path ⟨[m],_⟩ [k,v]) _ => do
    guard (m.text == "Map")
    return .map (← column l k) (← column l v)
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

/-- A bare constructor must be unique. Never use declaration order to break a tie. -/
def Layout.tagFor (l : Layout) (x : String) (owner : Option String := none) : Option Tag := do
  let [(_,c)] := l.tags.filter (fun (n,c) => n == x && owner.all (· == c.owner)) | none
  return c

def variableName (l : Layout) (x : String) : Bool :=
  x != "self" && x != "None" && x != "Some" && !x.startsWith "#" && !x.isEmpty && (l.tags.lookup x).isNone

def nonemptySet (head : Term) : List Term → Term
  | [] => .singleton head
  | x :: xs => .insert head (nonemptySet x xs)

def binder (l : Layout) : Binder → Option (String × Term)
  | .mk (.mk (.path ⟨[x],_⟩) _) (.type t) _ => do
    guard (variableName l x.text)
    let a ← bare t
    if let some d := l.ranges.lookup a then return (x.text,d)
    if a == "Bool" then return (x.text,nonemptySet (.flag false) [.flag true])
    let tags := l.tags.filter (·.2.owner == a)
    if let hd :: tl := tags then
      guard (tags.all (fun (_,c) => c.positional.isEmpty && c.field.isNone))
      return (x.text,nonemptySet (hd.2.inject (.flag false)) (tl.map (·.2.inject (.flag false))))
    if a == l.atom then return (x.text,.primary)
    return (x.text,.carrier a (← l.more.lookup a))
  | _ => none

def element : Option Shape → Option Shape
  | some (.set v) | some (.seq v) | some (.map _ v) | some (.sum .bool v) => some v
  | _ => none

def hint (l : Layout) : Expr → Option Shape
  | .mk (.field (.mk .selfValue _) f) _ => l.columns.lookup f.text
  | .mk (.field (.mk (.path ⟨[x],_⟩) _) f) _ =>
    if l.stateLocals.contains x.text then l.columns.lookup f.text else do
      let .named key _ ← l.hints.lookup x.text | none
      (← l.records.lookup key).lookup f.text
  | .mk (.setOf (.mk (.path ⟨[x],_⟩) _) [.mk (.mk (.path ⟨[y],_⟩) _) (.in_ d) _] _) _ =>
    if x.text == y.text then hint l d else none
  | .mk (.setOf (.mk (.path ⟨[x],_⟩) _) [.mk (.mk (.path ⟨[y],_⟩) _) (.type t) _] _) _ =>
    if x.text == y.text then (column l t).map Shape.set else none
  | .mk (.method (.mk .selfValue _) m _) _ => (l.methods.find? (·.key == m.text)).map Function.result
  | .mk (.range ..) _ => some (.set .int)
  | .mk (.binary .union a _) _ | .mk (.binary .intersect a _) _
  | .mk (.binary .sub a _) _ => hint l a
  | .mk (.index e _) _ => element (hint l e)
  | .mk (.quant .choose [.mk _ (.in_ d) _] _) _ => element (hint l d)
  | .mk (.call (.mk (.path ⟨[f],_⟩) _) _) _ => (l.functions.find? (·.key == f.text)).map Function.result
  | .mk (.binary .concat e _) _ => hint l e
  | .mk (.method e m _) _ =>
    if m.text == "subsets" then (hint l e).map Shape.set
    else if ["update","push","slice"].contains m.text then hint l e else none
  | .mk (.path ⟨[x],_⟩) _ => l.hints.lookup x.text <|> (l.constants.find? (·.key == x.text)).map Function.result
  | _ => none

/-- Closed variant names and single-field constructors. A pun must
resolve to a local. The payload annotation comes from the declaration. -/
def literal (l : Layout) (locals : List String) : Expr → Option Term
  | e@(.mk (.path ⟨[x],_⟩) _) => do
    if locals.contains x.text then return .piece (.inline e)
    let c ← l.tagFor x.text
    guard (c.field.isNone && c.positional.isEmpty)
    return c.inject (.flag false)
  | .mk (.path ⟨[o,x],_⟩) _ => do
    let c ← l.tagFor x.text (some o.text)
    guard (c.field.isNone && c.positional.isEmpty)
    return c.inject (.flag false)
  | .mk (.struct ⟨[x],_⟩ [] [(k,value)] none) _ => do
    let c ← l.tagFor x.text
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

abbrev Reader := Layout → Bool → List String → Option Shape → Expr → Option Term

def interval (lo hi : Term) (inclusive : Bool) : Term :=
  if inclusive then .range lo hi else
    .bind "#lo" lo (.bind "#hi" hi
      (.select (.eq (.name "#hi") (.int (-9223372036854775808))) (.emptySet .int)
        (.range (.name "#lo") (.sub (.name "#hi") (.int 1)))))

def minMax (s : Term) (least : Bool) : Term :=
  let x := Term.name "#x"
  let y := Term.name "#y"
  .bind "#set" s (.pick "#x" (.name "#set") (.all "#y" (.name "#set")
    (.negate (if least then .lt y x else .lt x y))))

def applyFn (visit : Reader) (l : Layout) (receiver : Bool) (locals : List String)
    (f : Function) (args : List Arg) : Option Term := do
  guard (args.length == f.params.length)
  let actual ← (f.params.zip args).mapM fun
    | ((x,t),.mk none a) => do return (x,Term.ascribe t (← visit l receiver locals (some t) a))
    | _ => none
  let useArgs := actual.foldr (fun (x,_) b => Term.bind x (.name ("#actual." ++ x)) b)
    (Term.ascribe f.result f.body)
  return actual.foldr (fun (x,v) b => Term.bind ("#actual." ++ x) v b) useArgs

structure Iter where
  key : String
  values : Term
  projections : List (String × Term) := []

def Iter.body (i : Iter) (e : Term) := i.projections.foldr (fun (x,v) b => Term.bind x v b) e

def iterations (visit : Reader) (l : Layout) (receiver : Bool) (locals : List String)
    (bs : List Binder) : Option (Layout × List String × List Iter) := do
  guard (!bs.isEmpty)
  let mut bound := []
  let mut iters := []
  let mut here := l
  for b in bs do
    let .mk pat d _ := b
    let vals ← match d with
      | .type _ => (binder here b).map Prod.snd
      | .in_ e => visit here receiver (bound ++ locals) none e
    let (keys,iter) ← match pat with
      | .mk (.path ⟨[x],_⟩) _ => some ([x.text], {key := x.text, values := vals : Iter})
      | .mk (.tuple [.mk (.path ⟨[x],_⟩) _, .mk (.path ⟨[y],_⟩) _]) _ =>
        let key := "#pair." ++ toString iters.length
        some ([x.text,y.text], ⟨key,vals,[(x.text,.left (.name key)),(y.text,.right (.name key))]⟩)
      | _ => none
    guard (keys.all (variableName l) && distinct (keys ++ bound))
    let hs := match d,keys with
      | .in_ e,[x] => (element (hint here e)).toList.map (x,·)
      | _,_ => []
    here := here.shadow keys
    here := {here with hints := hs ++ here.hints}
    bound := keys ++ bound
    iters := iter :: iters
  return (here,bound ++ locals,iters.reverse)

def setBody (xs : List Iter) (guard value : Term) : Option Term :=
  match xs with
  | [] => none
  | [i] => some (.collectSet i.key i.values (i.body guard) (i.body value))
  | i :: tail => do
    return .flatten (.collectSet i.key i.values (.flag true) (i.body (← setBody tail guard value)))

-- An annotation must be representable by its shape alone. Do not erase a range.
def localType (l : Layout) : TypeExpr → Option Shape
  | .mk (.tuple [x,y]) _ => do return .pair (← localType l x) (← localType l y)
  | .mk (.path ⟨[s],_⟩ [x]) _ => do
    guard (s.text == "Set")
    return .set (← localType l x)
  | .mk (.path ⟨[x],_⟩ []) _ =>
    if x.text == "Int" then some .int else if x.text == "Bool" then some .bool
    else atomShape l.atom l.more x.text
  | _ => none

def localBindings (visit : Reader) (l : Layout) (receiver : Bool) (locals : List String)
    (stmts : List Stmt) : Option (Layout × List String × List (String × Term)) := do
  let mut ctx := l
  let mut names := locals
  let mut bound := []
  for s in stmts do
    let .let_ pat ann rhs _ := s | none
    let expected ← ann.mapM (localType ctx)
    let value ← visit ctx receiver names expected rhs
    let v := expected.elim value (fun t => Term.ascribe t value)
    let t := expected <|> hint ctx rhs
    let (keys,defs,hs) ← match pat with
      | .mk (.path ⟨[x],_⟩) _ => some ([x.text],[(x.text,v)],t.toList.map (x.text,·))
      | .mk (.tuple [.mk (.path ⟨[x],_⟩) _,.mk (.path ⟨[y],_⟩) _]) _ => do
        let some (.pair a b) := t | none
        -- Stage the old environment's RHS exactly once, before either name shadows it.
        let tmp := "#let"
        some ([x.text,y.text],[(tmp,v),(x.text,Term.left (.name tmp)),(y.text,Term.right (.name tmp))],
          [(x.text,a),(y.text,b)])
      | _ => none
    guard (distinct keys && keys.all (variableName l))
    bound := defs.reverse ++ bound
    names := keys ++ names
    ctx := ctx.shadow keys
    ctx := {ctx with hints := hs ++ ctx.hints}
  return (ctx,names,bound.reverse)

def actuals (expression : Reader) (l : Layout) (receiver : Bool) (xs : List String) :
    List Arg → List Param → Option (List Term)
  | [], [] => some []
  | .mk none e :: rest, .mk _ ty _ :: ps => do
    let dst ← Raw.Provider.scalar ty
    let a ← if shared l l.scalarNames e then do
        match h : Raw.Provider.scope l.scalarParams with
        | some env => some (Term.piece (.argument ⟨e,dst,l.scalarParams,env,Raw.Provider.scope_iff.mp h⟩))
        | none => none
      else expression l receiver xs (some (ofScalar dst)) e
    return a :: (← actuals expression l receiver xs rest ps)
  | _, _ => none

def optionArms : List Arm → Option (Expr × String × Expr)
  | [.mk (.mk (.path ⟨[n],_⟩) _) b _,
     .mk (.mk (.positional ⟨[s],_⟩ [.mk (.path ⟨[x],_⟩) _]) _) a _]
  | [.mk (.mk (.positional ⟨[s],_⟩ [.mk (.path ⟨[x],_⟩) _]) _) a _,
     .mk (.mk (.path ⟨[n],_⟩) _) b _] => do
    guard (s.text == "Some" && n.text == "None")
    return (b,x.text,a)
  | _ => none

def caseLabels (l : Layout) (arms : List Arm) : Option (List (Term × Expr)) := do
  let rows ← arms.mapM fun
    | .mk pat body _ => do
      let ps := match pat with | .mk (.or ps) _ => ps | _ => [pat]
      guard (!ps.isEmpty)
      ps.mapM fun
        | .mk (.path ⟨[x],_⟩) _ => do
          let c ← l.tagFor x.text
          guard (c.field.isNone && c.positional.isEmpty)
          return (c,body)
        | _ => none
  let cs := rows.flatten
  let owner := (← cs.head?).1.owner
  guard (!owner.isEmpty && cs.all (·.1.owner == owner) && distinct (cs.map (·.1.name)) &&
    cs.length == (l.tags.filter (·.2.owner == owner)).length)
  return cs.map fun (c,v) => (Term.eq (.name "#case") (c.inject (.flag false)),v)

-- Syntax budget only. Exhaustion refuses the input before evidence or search.
def subrecord (visit : Reader) (l : Layout) (receiver : Bool) (xs : List String)
    (key : String) (cols : List (String × Shape)) (fields : List (Ident × Option Expr))
    (base : Option Expr) : Option Term := do
  let keys := cols.map Prod.fst
  let supplied := fields.map (·.1.text)
  guard (distinct supplied && supplied.all keys.contains)
  let values ← cols.mapM fun (k,t) => do
    match fields.find? (·.1.text == k) with
    | some (_,some e) => visit l receiver xs (some t) e
    | some (id,none) =>
      guard (xs.contains k)
      return .piece (.inline (Raw.path id id.span id.span))
    | none =>
      guard base.isSome
      project k (.name "#base") keys
  let v := Term.brand key (← pack Term.join values)
  match base with
  | none => return v
  | some e =>
    let b ← visit l receiver xs (l.variants.lookup key) e
    return .bind "#base" (.unbrand key b) v

def recordField (l : Layout) (t : Shape) (e : Term) (k : String) : Option Term := do
  let .named key _ := t | none
  let cols ← l.records.lookup key
  project k (.unbrand key e) (cols.map Prod.fst)

def injectArgs (read : Reader) (l : Layout) (receiver : Bool) (locals : List String)
    (c : Tag) (args : List Arg) : Option Term := do
  guard (!args.isEmpty && c.positional.length == args.length)
  let fields ← (c.positional.zip args).mapM fun
    | (t,.mk none e) => read l receiver locals (some t) e
    | _ => none
  return c.inject (.ascribe c.arg (← pack Term.join fields))

def visit : Nat → Reader
  | 0 => fun _ _ _ _ _ => none
  | fuel + 1 => fun l receiver locals want input =>
    let expression := visit fuel
    match input with
    | .mk (.seq []) sp => do
      let some (.seq t) := want | none
      if t == .int then return .piece (.emptyInts sp)
      return .emptySeq t
    | e@(.mk (.seq [x]) _) => do
      if shared l locals e then return .piece (.inline e)
      return .seqOne (← expression l receiver locals (element want) x)
    | e@(.mk (.bool _) _) | e@(.mk (.int _) _) | e@(.mk (.unary .neg _) _)
    | e@(.mk (.seq _) _) => do
      guard (shared l locals e)
      return .piece (.inline e)
    | e@(.mk (.block (.mk stmts v _)) _) => do
      if shared l locals e then return .piece (.inline e)
      let (ctx,ys,defs) ← localBindings expression l receiver locals stmts
      return defs.foldr (fun (x,a) b => Term.bind x a b) (← expression ctx receiver ys want v)
    | e@(.mk (.path ⟨[x],_⟩) _) => do
      if x.text == "None" then
        let some (.sum .bool t) := want | none
        return .inl t (.flag false)
      if !locals.contains x.text then
        if let some c := l.constants.find? (·.key == x.text) then return .ascribe c.result c.body
        if let some a := l.labels.lookup x.text then return a
      literal l locals e
    | e@(.mk (.path ⟨[_,_],_⟩) _) => literal l locals e
    | e@(.mk (.struct ⟨[id],_⟩ [] fields base) _) => do
      if let some cols := l.records.lookup id.text then
        return ← subrecord expression l receiver locals id.text cols fields base
      literal l locals e
    | .mk (.unary .not e) _ => do return .negate (← expression l receiver locals none e)
    | .mk (.set []) _ => do
      let some (.set t) := want | none
      return .emptySet t
    | .mk (.set (x :: xs)) _ => do
      let visit := expression l receiver locals (element want)
      return nonemptySet (← visit x) (← xs.mapM visit)
    | .mk (.method (.mk .selfValue _) m args) _ => do
      guard receiver
      if let some f := l.methods.find? (·.key == m.text) then return ← applyFn expression l receiver locals f args
      guard args.isEmpty
      l.tests.lookup m.text
    | .mk (.field (.mk (.field (.mk .selfValue _) parent) _) f) _ => do
      guard receiver
      if l.outer.map Prod.fst == some parent.text then return ← project f.text (.name "self") l.fields
      guard l.outer.isNone
      recordField l (← l.columns.lookup parent.text)
        (← project parent.text (.name "self") l.fields) f.text
    | .mk (.field (.mk (.path ⟨[x],_⟩) _) f) _ => do
      guard (locals.contains x.text)
      if l.stateLocals.contains x.text then return ← project f.text (.name x.text) l.fields
      recordField l (← l.hints.lookup x.text) (.name x.text) f.text
    | .mk (.field (.mk .selfValue _) f) _ => do
      guard (receiver && l.outer.isNone)
      project f.text (.name "self") l.fields
    | .mk (.field e f) _ => do
      recordField l (← hint l e) (← expression l receiver locals none e) f.text
    | .mk (.binary .lt x y) _ => do
      return .lt (← expression l receiver locals (some .int) x)
        (← expression l receiver locals (some .int) y)
    | .mk (.binary op x y) _ => do
      let a ← expression l receiver locals (hint l y) x
      let b ← expression l receiver locals (hint l x) y
      match op with
      | .concat => return .append a b
      | .add => return .add a b
      | .mul => return .times a b
      | .div => return .quot a b
      | .rem => return .rem a b
      | .ge => return .negate (.lt a b)
      | .gt => return .lt b a
      | .le =>
        if let some (.set k) := hint l x then return .eq (.diff a b) (.emptySet k)
        return .negate (.lt b a)
      | .sub => match hint l x with
        | some (.set _) => return .diff a b
        | _ => match y with
          | .mk (.set _) _ => return .diff a b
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
      let v ← expression l receiver locals none t
      if let some (.seq _) := hint l t then return .atIndex v (← expression l receiver locals (some .int) k)
      return .index v (← expression l receiver locals none k)
    | .mk (.method t m [.mk none e]) _ => do
      guard (m.text == "push")
      let v ← expression l receiver locals none t
      return .append v (.seqOne (← expression l receiver locals (element (hint l t)) e))
    | .mk (.method t m []) _ => do
      let v ← expression l receiver locals none t
      if let some (.seq _) := hint l t then
        if m.text == "head" then return .head v
        if m.text == "tail" then return .tail v
        if m.text == "is_empty" then return .eq (.size v) (.int 0)
        guard (m.text == "len")
        return .size v
      if m.text == "is_empty" then return .eq (.card v) (.int 0)
      if m.text == "subsets" then return .power v
      if m.text == "keys" then return .keys v
      if m.text == "min" || m.text == "max" then return minMax v (m.text == "min")
      guard (m.text == "len")
      if let some (.set _) := hint l t then return .card v
      if let .mk (.setOf ..) _ := t then return .card v
      if let .mk (.binary .intersect ..) _ := t then return .card v
      return .len v
    | .mk (.method t m [.mk none k,.mk none v]) _ => do
      if m.text == "slice" then
        return .slice (← expression l receiver locals none t)
          (← expression l receiver locals (some .int) k) (← expression l receiver locals (some .int) v)
      guard (m.text == "update")
      return .update (← expression l receiver locals none t) (← expression l receiver locals none k)
        (← expression l receiver locals (element (hint l t)) v)
    | .mk (.range lo hi incl) _ => do
      return interval (← expression l receiver locals (some .int) lo)
        (← expression l receiver locals (some .int) hi) incl
    | .mk (.tuple [a,b]) _ => do
      let (u,v) := match want with
        | some (.pair x y) => (some x,some y)
        | _ => (none,none)
      return .join (← expression l receiver locals u a) (← expression l receiver locals v b)
    | .mk (.tuple [a,b,c]) _ => do
      let (x,y,z) := match want with
        | some (.named "#triple" (.pair x (.pair y z))) => (some x,some y,some z)
        | _ => (none,none,none)
      let read := expression l receiver locals
      return .brand "#triple" (.join (← read x a) (.join (← read y b) (← read z c)))
    | .mk (.component e i _) _ => do
      let v ← expression l receiver locals none e
      if let some (.named "#triple" _) := hint l e then
        let u := Term.unbrand "#triple" v
        match i with
        | 0 => return .left u
        | 1 => return .left (.right u)
        | 2 => return .right (.right u)
        | _ => none
      guard (i < 2)
      return if i == 0 then .left v else .right v
    | .mk (.setOf e bs pred) _ => do
      let (ctx,ys,it) ← iterations expression l receiver locals bs
      let p ← match pred with
        | none => some (Term.flag true)
        | some f => expression ctx receiver ys (some .bool) f
      setBody it p (← expression ctx receiver ys (element want) e)
    | .mk (.map entries) _ => do
      let some (.map k t) := want | none
      let pairs ← entries.mapM fun (x,v) => do
        return (← expression l receiver locals (some k) x, ← expression l receiver locals (some t) v)
      return pairs.foldl (fun m (x,v) => Term.update m x v) (.emptyMap k t)
    | .mk (.quant q bs (.mk stmts e _)) _ => do
      let (ctx,ys,it) ← iterations expression l receiver locals bs
      let (ctx,ys,defs) ← localBindings expression ctx receiver ys stmts
      let v := defs.foldr (fun (x,a) b => Term.bind x a b) (← expression ctx receiver ys (some .bool) e)
      let all := fun (b : Term) => it.foldr (fun i a => Term.all i.key i.values (i.body a)) b
      match q with
      | .all => return all v
      | .exists_ => return .negate (all (.negate v))
      | .choose =>
        let [i] := it | none
        guard i.projections.isEmpty
        return .pick i.key i.values v
      | _ => none
    | .mk (.mapOf (.mk (.tuple [.mk (.path ⟨[x],_⟩) _,.mk (.path ⟨[y],_⟩) _]) _) e [a,b]) _ => do
      let (ctx,ys,[i,j]) ← iterations expression l receiver locals [a,b] | none
      guard (i.projections.isEmpty && j.projections.isEmpty && i.key == x.text && j.key == y.text)
      let pairs ← setBody [i,j] (.flag true) (.join (.name i.key) (.name j.key))
      let body ← expression ctx receiver ys (element want) e
      return .tabulate "#keys" pairs (.bind i.key (.left (.name "#keys"))
        (.bind j.key (.right (.name "#keys")) body))
    | .mk (.mapOf (.mk (.path ⟨[k],_⟩) _) e [b]) _ => do
      let (ctx,ys,[i]) ← iterations expression l receiver locals [b] | none
      guard (k.text == i.key)
      return .tabulate k.text i.values (← expression ctx receiver ys (element want) e)
    | e@(.mk (.if_ cond (.mk [] yes _) (some (.mk (.block (.mk [] no _)) _))) _) => do
      if shared l locals e && ((want.bind Shape.scalar?).isSome || sharedResult l.scalarNames e) then
        return .piece (.inline e)
      return .select (← expression l receiver locals none cond) (← expression l receiver locals want yes)
        (← expression l receiver locals want no)
    | e@(.mk (.if_ c yes@(.mk ss v sp) (some b)) _) => do
      if shared l locals e then return .piece (.inline e)
      let a := if ss.isEmpty then v else Expr.mk (.block yes) sp
      return .select (← expression l receiver locals (some .bool) c)
        (← expression l receiver locals want a) (← expression l receiver locals want b)
    | .mk (.call (.mk (.genericPath ⟨[owner],_⟩ [ty] (some member)) _) args) _ => do
      let t ← target l owner member ty
      bindInstance l t (← actuals expression l receiver locals args t.context.body.params) want
    | .mk (.call (.mk (.path ⟨[owner,id],_⟩) _) args) _ => do
      if let some c := l.tagFor id.text (some owner.text) then
        return ← injectArgs expression l receiver locals c args
      guard (owner.text == l.owner)
      let f ← l.functions.find? (·.key == (owner.text ++ "::" ++ id.text))
      applyFn expression l receiver locals f args
    | .mk (.call (.mk (.path ⟨[id],_⟩) _) args) _ => do
      if id.text == "maps" then
        let [.mk none d,.mk none r] := args | none
        return .allMaps (← expression l receiver locals none d) (← expression l receiver locals none r)
      if id.text == "Some" then
        let [.mk none a] := args | none
        return .inr .bool (← expression l receiver locals (element want) a)
      if let some c := l.tagFor id.text then
        return ← injectArgs expression l receiver locals c args
      let f ← l.functions.find? (·.key == id.text)
      applyFn expression l receiver locals f args
    | .mk (.match_ e arms) _ => do
      if let some (absent,x,present) := optionArms arms then
        guard (variableName l x)
        let ctx := l.shadow [x]
        let hs := (element (hint l e)).toList.map (x,·)
        return .casesOnSum (← expression l receiver locals none e) "#none"
          (← expression l receiver locals want absent) x
          (← expression {ctx with hints := hs ++ ctx.hints} receiver (x :: locals) want present)
      let cases ← caseLabels l arms
      let rows ← cases.mapM fun (test,b) => do return (test,← expression l receiver locals want b)
      let (_,v) :: rest := rows.reverse | none
      return .bind "#case" (← expression l receiver locals none e)
        (rest.foldl (fun no (test,yes) => Term.select test yes no) v)
    | _ => none

def expression : Reader := visit 256

def assignments (l : Layout) (receiver : Bool) (locals : List String)
    (fields : List (Ident × Option Expr)) (base : String := "self") : Option Step := do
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
      project name (.name base) l.fields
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
  let c ← l.tagFor id.text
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
  return ⟨l.owner,state,init,← dispatch l helpers [] next,helpers,l.functions,predicates,generated,l.constants,l.methods,l.ranges⟩

/-- A range in a type has closed endpoints. In particular a body local
called N cannot rebind N inside the declaration of its parameter type. -/
def bound (l : Layout) (a b : Expr) (incl : Bool) : Option Term := do
  let read := fun e => expression l false [] (some .int) e
  return interval (.ascribe .int (← read a)) (.ascribe .int (← read b)) incl

/-- A range nested under a collection is checked at every stored key
and value. The synthetic binder at each nesting level is fresh. -/
def invariant (l : Layout) (depth : Nat) (e : Term) : TypeExpr → Option (Option Term)
  | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ =>
    some (some (.member e (.range (.int lo) (.int hi))))
  | .mk (.range lo hi incl) _ => do return some (.member e (← bound l lo hi incl))
  | .mk (.path ⟨[id],_⟩ []) _ =>
    some (((l.ranges.lookup id.text).map (Term.member e)) <|>
      ((l.payloadChecks.lookup id.text).map (Term.bind "#variant" e)))
  | .mk (.path ⟨[id],_⟩ [t]) _ => do
    let x := "#field." ++ toString depth
    let pred ← invariant l (depth+1) (.name x) t
    if id.text == "Set" then return pred.map (Term.all x e)
    if id.text == "Seq" then
      -- Match Tr.seqElems, including the empty interval at length zero.
      let s := "#seq." ++ toString depth
      let i := "#pos." ++ toString depth
      let elems := Term.bind s e (.collectSet i (.range (.int 1) (.size (.name s))) (.flag true)
        (.atIndex (.name s) (.sub (.name i) (.int 1))))
      return pred.map (Term.all x elems)
    guard (id.text == "Option")
    return pred.map (Term.casesOnSum e "#unused" (.flag true) x)
  | .mk (.path ⟨[id],_⟩ [k,v]) _ => do
    guard (id.text == "Map")
    let x := "#key." ++ toString depth
    let a ← invariant l (depth+1) (.name x) k
    let b ← invariant l (depth+1) (.index e (.name x)) v
    return (pack Term.conj (a.toList ++ b.toList)).map (Term.all x (.keys e))
  | .mk (.tuple [x,y]) _ => do
    let a ← invariant l (depth+1) (.left e) x
    let b ← invariant l (depth+1) (.right e) y
    return pack Term.conj (a.toList ++ b.toList)
  | .mk (.tuple [x,y,z]) _ => do
    let u := Term.unbrand "#triple" e
    let a ← invariant l (depth+1) (.left u) x
    let b ← invariant l (depth+1) (.left (.right u)) y
    let c ← invariant l (depth+1) (.right (.right u)) z
    return pack Term.conj (a.toList ++ b.toList ++ c.toList)
  | _ => none

def stateBounds (l : Layout) (fields : List FieldDecl) : Option (Option Term) := do
  let checks ← fields.mapM fun f => do
    invariant l 0 (← project f.name.text (.name "self") l.fields) f.ty
  return pack Term.conj (checks.filterMap id)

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
  guard (distinct ([a.text,stateName,"Self","Bool","Int","Map","Set","Seq"] ++
    ["Option","Nat"] ++ (family.map Family.owner).toList ++ moreDomains.map Prod.fst ++ types.map Prod.fst ++ (outer.map Prod.snd).toList))
  let l : Layout := {atom := a.text, variants := types, owner := stateName, outer := outer,
                     tags := tags, fields := fields.map (·.name.text), more := moreDomains, family := family}
  guard (distinct l.fields)
  let columns ← fields.mapM (fun f => fieldShape l f.ty)
  let state ← pack Shape.pair columns
  let generated ← stateBounds l fields
  -- An omitted invariant list can request deadlock freedom alone.
  -- A present empty list cannot silently replace a named request.
  guard (generated.isSome || !h.invs.isEmpty || (h.deadlock && match h.tail with
    | .plain => true | _ => false))
  let gs ← functions.mapM (global l)
  declarations {l with columns := l.fields.zip columns, functions := gs} state generated fs h

end F0029.Machine
