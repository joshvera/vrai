import ModelSource

namespace F0029.Machine
open Surface

structure Helper where
  key : String
  formal : String
  body : Step

structure Program where
  owner : String
  state : TypedTLA.Ty
  init : Step
  next : Step
  helpers : List Helper
  predicates : List (String × Term)

/- The source interpreter resolves names and field positions once, independently
of typing, lowering and verdicts. One atom type, a nullary enum and
a nonempty state record, with one non-generic inherent implementation. -/
structure Layout where
  atom : String
  phase : String
  owner : String
  phaseTy : TypedTLA.Ty
  tags : List (String × Term)
  fields : List String
  tests : List (String × Term) := []

/-- Constructor order determines the right-nested sum. Each nullary
constructor has the same unit representation as the original three. -/
def alternatives : List String → Option (TypedTLA.Ty × List (String × Term))
  | [] => none
  | [a] => some (.bool,[(a,.flag false)])
  | a :: b :: rest => do
    let (t,ts) ← alternatives (b :: rest)
    return (.sum .bool t, (a,.inl t (.flag false)) ::
      ts.map fun (name,e) => (name,.inr .bool e))


def bare : TypeExpr → Option String
  | .mk (.path ⟨[id],_⟩ []) _ => some id.text
  | _ => none

def distinct (xs : List String) : Bool :=
  xs.all (!·.isEmpty) && decide xs.Nodup

def scalar (l : Layout) (t : TypeExpr) : Option TypedTLA.Ty := do
  let id ← bare t
  if id == "Int" then return .int
  if id == "Bool" then return .bool
  if id == l.phase then return l.phaseTy
  none

def column (l : Layout) : TypeExpr → Option TypedTLA.Ty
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

/-- Resolve a helper in the callee's scope, before inserting it into
the caller. Never let a free name accidentally capture the dispatcher. -/
def term (l : Layout) (receiver : Bool) (locals : List String) : Expr → Option Term
  | .mk (.bool b) _ => some (.flag b)
  | .mk (.int z) _ => some (.int z)
  | .mk (.path ⟨[x],_⟩) _ =>
    if locals.contains x.text then some (.name x.text)
    else l.tags.lookup x.text
  | .mk (.unary .not e) _ => do return .negate (← term l receiver locals e)
  | .mk (.set xs) _ => do
    guard (!xs.isEmpty)
    let ts ← xs.mapM fun
      | .mk (.path ⟨[x],_⟩) _ => l.tags.lookup x.text
      | _ => none
    return ts.foldr Term.insert (.emptySet l.phaseTy)
  | .mk (.method (.mk .selfValue _) m []) _ => do
    guard receiver
    l.tests.lookup m.text
  | .mk (.field (.mk .selfValue _) f) _ => do
    guard receiver
    project f.text (.name "self") l.fields
  | .mk (.binary op x y) _ => do
    let a ← term l receiver locals x
    let b ← term l receiver locals y
    match op with
    | .add => return .add a b
    | .eq => return .eq a b
    | .ne => return .negate (.eq a b)
    | .in_ => return .member a b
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

def record (l : Layout) (formal : Option String) : Expr → Option Step
  | .mk (.struct ⟨[id],_⟩ [] fields base) _ => do
    match base, formal with
    | none, none => guard (id.text == l.owner)
    | some (.mk .selfValue _), some _ => guard (id.text == "Self")
    | _, _ => none
    let names := fields.map (·.1.text)
    guard (distinct names && names.all l.fields.contains)
    let values ← l.fields.mapM fun name => do
      match fields.find? (·.1.text == name) with
      | some (_, some e) => term l formal.isSome formal.toList e
      | some (_, none) => none
      | none =>
        guard base.isSome
        project name (.name "self") l.fields
    return .give (← pack Term.join values)
  | _ => none

def guarded (l : Layout) (x : String) : Block → Option Step
  | .mk [.require test _] tail _ => do
    return .require (← term l true [x] test) (← record l (some x) tail)
  | _ => none

def choices (l : Layout) (x : String) : Block → Option Step
  | .mk [] (.mk (.any [] (.arms [.mk (.block a) _,.mk (.block b) _])) _) _ => do
    return .either (← guarded l x a) (← guarded l x b)
  | b => guarded l x b

def helper (l : Layout) (f : FnItem) : Option Helper := do
  let [.mk x t _] := f.params | none
  guard (f.kind == .action && bare f.ret == some l.owner && bare t == some l.atom &&
    variableName l x.text)
  return ⟨f.name.text, x.text, ← choices l x.text f.body⟩

def predicate (l : Layout) (f : FnItem) : Option (String × Term) := do
  guard (f.kind == .fn && bare f.ret == some "Bool" && f.params.isEmpty)
  let .mk [] e _ := f.body | none
  return (f.name.text, ← term l true [] e)

def invoke (hs : List Helper) (arg : String) : Expr → Option Step
  | .mk (.method (.mk .selfValue _) key [.mk none (.mk (.path ⟨[x],_⟩) _)]) _ => do
    guard (x.text == arg)
    let h ← hs.find? (·.key == key.text)
    return .call h.key h.formal (.name arg) h.body
  | _ => none

def dispatch (l : Layout) (hs : List Helper) : Block → Option Step
  | .mk [] (.mk (.any [b] (.block (.mk [] (.mk (.any [] (.arms [x,y])) _) _))) _) _ => do
    let q ← binder l b
    return .each q (.either (← invoke hs q x) (← invoke hs q y))
  | _ => none

def declarations (l : Layout) (state : TypedTLA.Ty) (fs : List FnItem) (h : Frame.Header) :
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
  let init ← record l none e
  let rest := fs.filter fun f => f.name.text != i.name.text && f.name.text != n.name.text
  -- Resolve closed predicates before helpers. Helpers may call a
  -- predicate on self. Recursion and caller-local capture cannot resolve.
  let predicates ← (rest.filter (·.kind == .fn)).mapM (predicate l)
  let helpers ← (rest.filter (·.kind == .action)).mapM (helper {l with tests := predicates})
  return ⟨l.owner,state,init,← dispatch l helpers n.body,helpers,predicates⟩

def resolve (g : Graph) (h : Frame.Header) : Option Program := do
  let [file] := g.files | none
  let .type ⟨a,[],.atoms,_⟩ :: .type ⟨v,[],.variant ctors,_⟩ ::
      .struct ⟨s,[],fields,[],_⟩ :: .impl ⟨[],[],none,[],owner,[],fs,_⟩ :: more :=
    file.ast.items | none
  guard (more.all fun | .model _ => true | _ => false)
  guard (a.text == h.carrier.text && owner.text == s.text && !h.labels.isEmpty &&
    distinct (h.labels.map (·.text)) && !h.invs.isEmpty)
  let names ← ctors.mapM fun
    | ⟨x,.none,_⟩ => some x.text
    | _ => none
  guard (distinct [a.text,v.text,s.text,"Self","Bool","Int","Map"] &&
    names.length >= 2 && distinct ("self" :: names))
  let (phaseTy,tags) ← alternatives names
  let l : Layout := ⟨a.text,v.text,s.text,phaseTy,tags,fields.map (·.name.text),[]⟩
  guard (distinct l.fields)
  let state ← pack TypedTLA.Ty.pair (← fields.mapM (fun f => column l f.ty))
  declarations l state fs h

end F0029.Machine
