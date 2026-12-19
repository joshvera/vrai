import ModelSource

namespace F0029.Machine
open Surface

structure Helper where
  key : String
  formal : Option String
  body : Step

structure Program where
  owner : String
  state : TypedTLA.Ty
  init : Step
  next : Step
  helpers : List Helper
  predicates : List (String × Term)
  generated : Option Term

/-- Injection into a declaration-ordered sum. A nullary constructor
uses false for its unit. A named payload is checked before injection. -/
structure Tag where
  name : String
  field : Option String
  arg : TypedTLA.Ty
  inject : Term → Term

def alternatives : List Tag → Option (TypedTLA.Ty × List Tag)
  | [] => none
  | [a] => some (a.arg,[a])
  | a :: b :: rest => do
    let (t,ts) ← alternatives (b :: rest)
    let head := {a with inject := Term.inl t}
    let tail := ts.map fun tag => {tag with inject := Term.inr a.arg ∘ tag.inject}
    return (.sum a.arg t,head :: tail)

/- Resolve names and positions independently of the evidence checker.
One atom domain, variant declarations and a nonempty record, possibly
nested in a single field, with one non-generic inherent implementation. -/
structure Layout where
  atom : String
  variants : List (String × TypedTLA.Ty)
  owner : String
  outer : Option (String × String)
  tags : List (String × Tag)
  fields : List String
  sets : List (String × TypedTLA.Ty) := []
  tests : List (String × Term) := []

def bare : TypeExpr → Option String
  | .mk (.path ⟨[id],_⟩ []) _ => some id.text
  | _ => none

def distinct (xs : List String) : Bool :=
  xs.all (!·.isEmpty) && decide xs.Nodup

def scalar (l : Layout) (t : TypeExpr) : Option TypedTLA.Ty := do
  let id ← bare t
  if id == "Int" then return .int
  if id == "Bool" then return .bool
  if id == l.atom then return .atom
  l.variants.lookup id

def column (l : Layout) : TypeExpr → Option TypedTLA.Ty
  | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ => do
    guard (lo ≤ hi)
    return .int
  | .mk (.path ⟨[m],_⟩ [v]) _ => do
    guard (m.text == "Set")
    return .set (← scalar l v)
  | .mk (.path ⟨[m],_⟩ [k,v]) _ => do
    guard (m.text == "Map" && bare k == some l.atom)
    return .map .atom (← scalar l v)
  | t => scalar l t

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
  x != "self" && !x.isEmpty && (l.tags.lookup x).isNone

def binder (l : Layout) : Binder → Option String
  | .mk (.mk (.path ⟨[x],_⟩) _) (.type t) _ => do
    guard (variableName l x.text && bare t == some l.atom)
    return x.text
  | _ => none

/-- Closed variant names and single-field constructors. A pun must
resolve to a local. The payload annotation comes from the declaration. -/
def literal (l : Layout) (locals : List String) : Expr → Option Term
  | .mk (.path ⟨[x],_⟩) _ => do
    if locals.contains x.text then return .name x.text
    let c ← l.tags.lookup x.text
    guard c.field.isNone
    return c.inject (.flag false)
  | .mk (.struct ⟨[x],_⟩ [] [(k,value)] none) _ => do
    let c ← l.tags.lookup x.text
    guard (c.field == some k.text)
    let v ← match value with
      | none => do
        guard (locals.contains k.text)
        some (Term.name k.text)
      | some (.mk (.bool b) _) => some (.flag b)
      | some (.mk (.int z) _) => some (.int z)
      | some (.mk (.path ⟨[y],_⟩) _) => do
        guard (locals.contains y.text)
        some (.name y.text)
      | _ => none
    return c.inject (.ascribe c.arg v)
  | _ => none

def nonemptySet (head : Term) : List Term → Term
  | [] => .singleton head
  | x :: xs => .insert head (nonemptySet x xs)

/-- Resolve a helper in the callee's scope, before inserting it into
the caller. Never let a free name accidentally capture the dispatcher. -/
def term (l : Layout) (receiver : Bool) (locals : List String) : Expr → Option Term
  | .mk (.bool b) _ => some (.flag b)
  | .mk (.int z) _ => some (.int z)
  | e@(.mk (.path _) _) | e@(.mk (.struct ..) _) => literal l locals e
  | .mk (.unary .not e) _ => do return .negate (← term l receiver locals e)
  | .mk (.set (x :: xs)) _ => do
    let a ← literal l locals x
    let ts ← xs.mapM (literal l locals)
    return nonemptySet a ts
  | .mk (.method (.mk .selfValue _) m []) _ => do
    guard receiver
    l.tests.lookup m.text
  | .mk (.field (.mk (.field (.mk .selfValue _) parent) _) f) _ => do
    guard (receiver && l.outer.map Prod.fst == some parent.text)
    project f.text (.name "self") l.fields
  | .mk (.field (.mk .selfValue _) f) _ => do
    guard (receiver && l.outer.isNone)
    project f.text (.name "self") l.fields
  | .mk (.binary op x y) _ => do
    let a ← term l receiver locals x
    let b ← term l receiver locals y
    match op with
    | .add => return .add a b
    | .sub => return .sub a b
    | .eq => return .eq a b
    | .ne => return .negate (.eq a b)
    | .in_ => return .member a b
    | .union => return .union a b
    | .and => return .conj a b
    | .or => return .disj a b
    | .implies => return .implies a b
    | _ => none
  | .mk (.index t k) _ => do return .index (← term l receiver locals t) (← term l receiver locals k)
  | .mk (.method t m []) _ => do
    guard (m.text == "len")
    return .len (← term l receiver locals t)
  | .mk (.method t m [.mk none k,.mk none v]) _ => do
    guard (m.text == "update")
    return .update (← term l receiver locals t) (← term l receiver locals k) (← term l receiver locals v)
  | .mk (.quant .all bs (.mk [] e _)) _ => do
    let xs ← bs.mapM (binder l)
    guard (!xs.isEmpty && distinct xs)
    return xs.foldr Term.all (← term l receiver (xs ++ locals) e)
  | .mk (.mapOf (.mk (.path ⟨[k],_⟩) _) e [b]) _ => do
    let x ← binder l b
    guard (k.text == x)
    return .tabulate x (← term l receiver (x :: locals) e)
  | _ => none

def assignments (l : Layout) (receiver : Bool) (locals : List String)
    (fields : List (Ident × Option Expr)) : Option Step := do
  let names := fields.map (·.1.text)
  guard (distinct names && names.all l.fields.contains)
  let values ← l.fields.mapM fun name => do
    match fields.find? (·.1.text == name) with
    | some (_, some (.mk (.set []) _)) => do return Term.emptySet (← l.sets.lookup name)
    | some (_, some e) => term l receiver locals e
    | some (_, none) =>
      guard (locals.contains name)
      return Term.name name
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
  | .mk (.mk (.path ⟨[x],_⟩) _) (.in_ (.mk (.range (.mk (.int a) _) (.mk (.int z) _) true) _)) _ =>
    guard (variableName l x.text && !locals.contains x.text && decide (a ≤ z))
    return (x.text,Step.over x.text (.range (.int a) (.int z)))
  | _ =>
    let x ← binder l b
    guard (!locals.contains x)
    return (x, Step.each x)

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

def guarded (l : Layout) (xs : List String) : Block → Option Step
  | .mk [.require test _] tail _ => do
    return .require (← term l true xs test) (← construct l true xs tail)
  | _ => none

def choices (l : Layout) (xs : List String) : Block → Option Step
  | .mk [] (.mk (.any [] (.arms [.mk (.block a) _,.mk (.block b) _])) _) _ => do
    return .either (← guarded l xs a) (← guarded l xs b)
  | b => guarded l xs b

def helper (l : Layout) (f : FnItem) : Option Helper := do
  guard (f.kind == .action && bare f.ret == some l.owner)
  match f.params with
  | [] => return ⟨f.name.text, none, ← choices l [] f.body⟩
  | [.mk x t _] =>
    guard (bare t == some l.atom && variableName l x.text)
    return ⟨f.name.text, some x.text, ← choices l [x.text] f.body⟩
  | _ => none

def predicate (l : Layout) (f : FnItem) : Option (String × Term) := do
  guard (f.kind == .fn && bare f.ret == some "Bool" && f.params.isEmpty)
  let .mk [] e _ := f.body | none
  return (f.name.text, ← term l true [] e)

mutual
/-- Resolve only calls to already closed action bodies. -/
def dispatch (l : Layout) (hs : List Helper) (xs : List String) : Expr → Option Step
  | .mk (.any [b] (.block (.mk [] body _))) _ => do
    let x ← binder l b
    guard (!xs.contains x)
    return .each x (← dispatch l hs (x :: xs) body)
  | .mk (.any [] (.arms arms)) _ => do
    pack Step.either (← dispatchArms l hs xs arms)
  | .mk (.method (.mk .selfValue _) key args) _ => do
    let h ← hs.find? (·.key == key.text)
    match args, h.formal with
    | [], none => return h.body
    | [.mk none (.mk (.path ⟨[x],_⟩) _)], some formal =>
      guard (xs.contains x.text)
      return .call h.key formal (.name x.text) h.body
    | _, _ => none
  | _ => none

def dispatchArms (l : Layout) (hs : List Helper) (xs : List String) : List Expr → Option (List Step)
  | [] => some []
  | a :: rest => do return (← dispatch l hs xs a) :: (← dispatchArms l hs xs rest)
end

def declarations (l : Layout) (state : TypedTLA.Ty) (generated : Option Term)
    (fs : List FnItem) (h : Frame.Header) :
    Option Program := do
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
  -- Resolve closed predicates before helpers. Helpers may call a
  -- predicate on self. Recursion and caller-local capture cannot resolve.
  let predicates ← (rest.filter (·.kind == .fn)).mapM (predicate l)
  let helpers ← (rest.filter (·.kind == .action)).mapM (helper {l with tests := predicates})
  return ⟨l.owner,state,init,← dispatch l helpers [] next,helpers,predicates,generated⟩

def generatedCheck (l : Layout) (fields : List FieldDecl) : Option (Option Term) := do
  let tests ← fields.mapM fun f => do
    match f.ty with
    | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ =>
      let v ← project f.name.text (.name "self") l.fields
      return some (Term.member v (.range (.int lo) (.int hi)))
    | _ => return none
  return pack Term.conj (tests.filterMap id)

def tag (atom : String) (c : CtorDecl) : Option Tag := do
  match c.payload with
  | .none => return ⟨c.name.text,none,.bool,id⟩
  | .named [f] =>
    guard (!f.name.text.isEmpty)
    let ty ← bare f.ty
    guard (ty == "Bool" || ty == atom)
    return ⟨c.name.text,some f.name.text,if ty == atom then .atom else .bool,id⟩
  | _ => none

structure Variants where
  types : List (String × TypedTLA.Ty)
  tags : List (String × Tag)
  rest : List Item

def variants (atom : String) : List Item → Option Variants
  | .type ⟨v,[],.variant ctors,_⟩ :: rest => do
    guard (ctors.length >= 2)
    let (t,tags) ← alternatives (← ctors.mapM (tag atom))
    let more ← variants atom rest
    return ⟨(v.text,t) :: more.types,(tags.map fun c => (c.name,c)) ++ more.tags,more.rest⟩
  | xs => some ⟨[],[],xs⟩

def resolve (g : Graph) (h : Frame.Header) : Option Program := do
  let [file] := g.files | none
  let .type ⟨a,[],.atoms,_⟩ :: items := file.ast.items | none
  guard (a.text == h.carrier.text && !h.labels.isEmpty && distinct (h.labels.map (·.text)))
  let ⟨types,tags,items⟩ ← variants a.text items
  guard (distinct ("self" :: tags.map Prod.fst))
  -- Equal sum layouts would lose nominal distinctions during checking.
  guard (decide (types.map Prod.snd).Nodup)
  let .struct ⟨s,[],fields,[],_⟩ :: rest := items | none
  let (outer,stateName,rest) ← match rest with
    | .struct ⟨r,[],[f],[],_⟩ :: tail => do
      guard (bare f.ty == some s.text && !f.name.text.isEmpty)
      some (some (f.name.text,s.text),r.text,tail)
    | _ => some (none,s.text,rest)
  let .impl ⟨[],[],none,[],owner,[],fs,_⟩ :: more := rest | none
  guard (owner.text == stateName && more.all fun | .model _ => true | _ => false)
  guard (distinct ([a.text,stateName,"Self","Bool","Int","Map","Set"] ++
    types.map Prod.fst ++ (outer.map Prod.snd).toList))
  let l : Layout := ⟨a.text,types,stateName,outer,tags,fields.map (·.name.text),[],[]⟩
  guard (distinct l.fields)
  let columns ← fields.mapM (fun f => column l f.ty)
  let state ← pack TypedTLA.Ty.pair columns
  let sets := (l.fields.zip columns).filterMap fun
    | (x,.set t) => some (x,t)
    | _ => none
  let generated ← generatedCheck l fields
  guard (generated.isSome || !h.invs.isEmpty)
  declarations {l with sets := sets} state generated fs h

end F0029.Machine
