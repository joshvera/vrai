import ModelDeclarations

namespace F0029.Machine
open Surface

def stateValue (l : Layout) (receiver : Bool) (xs : List String) : Expr → Option Term
  | .mk .selfValue _ => do guard receiver; return .name "self"
  | .mk (.struct ⟨[id],_⟩ [] fields base) _ => do
    let root ← match base with
      | none => do guard (id.text == l.owner && fields.length == l.fields.length); some "self"
      | some (.mk .selfValue _) => do guard (receiver && id.text == "Self"); some "self"
      | some (.mk (.path ⟨[x],_⟩) _) => do
        guard (receiver && id.text == "Self" && l.stateLocals.contains x.text)
        some x.text
      | _ => none
    let .give v ← assignments l receiver xs fields root | none
    return v
  | .mk (.path ⟨[x],_⟩) _ => do guard (xs.contains x.text); return .name x.text
  | _ => none

def localRecord (l : Layout) : Expr → Bool
  | .mk (.struct ⟨[id],_⟩ [] _ _) _ => id.text == "Self" || id.text == l.owner
  | .mk (.if_ _ (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ =>
    localRecord l a && localRecord l b
  | _ => false

def actionValue (l : Layout) (receiver : Bool) (xs : List String) : Expr → Option Term
  | e@(.mk (.struct ..) _) => if localRecord l e then stateValue l receiver xs e
      else expression l receiver xs none e
  | e@(.mk (.if_ c (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _) => do
    if localRecord l e then
      return .select (← expression l receiver xs (some .bool) c)
        (← stateValue l receiver xs a) (← stateValue l receiver xs b)
    expression l receiver xs none e
  | e@(.mk (.method (.mk (.path ⟨[x],_⟩) _) m []) _) => do
    if let some f := l.methods.find? (·.key == m.text) then
      guard (xs.contains x.text && f.params.isEmpty)
      let t ← pack Shape.pair (l.columns.map Prod.snd)
      return .bind "self" (.ascribe t (.name x.text)) f.body
    expression l receiver xs none e
  | e => expression l receiver xs none e

def receiverCall (l : Layout) (hs : List Helper) (xs : List String) (name key : String)
    (args : List Arg) : Option Step := do
  let h ← hs.find? (·.key == key)
  guard (xs.contains name && args.length == h.params.length)
  let state ← pack Shape.pair (l.columns.map Prod.snd)
  let values ← (h.params.zip args).mapM fun
    | ((x,t),.mk none a) => do return (x,t,← expression l true xs (some t) a)
    | _ => none
  let params := values.foldr (fun (x,t,_) b => Step.call key x t (.name ("#arg." ++ x)) b) h.body
  let enter := Step.call key "self" state (.name "#receiver") params
  return .letVal "#receiver" (.name name)
    (values.foldr (fun (x,t,a) b => Step.call key ("#arg." ++ x) t a b) enter)

/-- A refutable positional binder either draws one payload or makes
the action unavailable. Inspect the scrutinee once. Never project a sum
until the corresponding tag is selected. -/
def matching (tag : Tag) (v : Term) : List Tag → Option Term
  | [] => none
  | [a] => some (if a.name == tag.name then .singleton v else .emptySet tag.arg)
  | a :: b :: rest => do
    let left := if a.name == tag.name then Term.singleton (.name "#found") else .emptySet tag.arg
    let right ← matching tag (.name "#rest") (b :: rest)
    return .casesOnSum v "#found" left "#rest" right

structure MatchRequest where
  values : Term
  names : List (String × Shape × Term)

def requestMatch (l : Layout) (xs : List String) (receiver : Bool) (p : Pattern) (e : Expr) :
    Option MatchRequest := do
  let .mk (.positional ⟨[id],_⟩ ps) _ := p | none
  let v ← expression l receiver xs none e
  let (types,values) ← if id.text == "Some" then do
      let some (.sum .bool t) := hint l e | none
      some ([t], Term.casesOnSum v "#absent" (.emptySet t) "#present" (.singleton (.name "#present")))
    else do
      let tag ← l.tagFor id.text
      guard (!tag.positional.isEmpty)
      let family := (l.tags.filter (·.2.owner == tag.owner)).map Prod.snd
      let values ← matching tag (.unbrand tag.owner v) family
      some (tag.positional,values)
  guard (types.length == ps.length)
  let slots := (List.range types.length).map fun i => "#slot." ++ toString i
  let mut names := []
  for ((pat,t),key) in (ps.zip types).zip slots do
    match pat with
    | .mk .wild _ => pure ()
    | .mk (.path ⟨[x],_⟩) _ =>
      guard (variableName l x.text)
      names := names ++ [(x.text,t,← project key (.name "#payload") slots)]
    | _ => none
  guard (distinct (names.map Prod.fst))
  return ⟨values,names⟩

abbrev Continue := Layout → List String → Option Step

def statements (receiver : Bool) (tail : Continue) :
    List Stmt → Layout → List String → Option Step
  | [], l, xs => tail l xs
  | .requireLet pat rhs _ :: rest, l, xs => do
    let req ← requestMatch l xs receiver pat rhs
    let keys := req.names.map Prod.fst
    let ctx := l.shadow keys
    let hints := req.names.map (fun (x,t,_) => (x,t)) ++ ctx.hints
    let body ← statements receiver tail rest {ctx with hints := hints} (keys ++ xs)
    return .over "#payload" req.values (req.names.foldr (fun (x,_,e) b => Step.letVal x e b) body)
  | .require e _ :: rest, l, xs => do
    return .require (← actionValue l receiver xs e) (← statements receiver tail rest l xs)
  | .let_ (.mk (.path ⟨[x],_⟩) _) none e _ :: rest, l, xs => do
    guard (variableName l x.text)
    let ctx := l.shadow [x.text]
    let domain := match e with
      | .mk (.call (.mk (.path ⟨[f],_⟩) _) [.mk none d]) _ => if f.text == "one_of" then some d else none
      | _ => none
    let t := domain.elim (hint l e) (fun d => element (hint l d))
    let next ← statements receiver tail rest {ctx with
      stateLocals := if localRecord l e then x.text :: ctx.stateLocals else ctx.stateLocals
      hints := t.toList.map (x.text,·) ++ ctx.hints} (x.text :: xs)
    if let some d := domain then return .over x.text (← expression l receiver xs none d) next
    return .letVal x.text (← actionValue l receiver xs e) next
  | .let_ (.mk (.tuple [.mk (.path ⟨[x],_⟩) _, .mk (.path ⟨[y],_⟩) _]) _) none e _ :: rest, l, xs => do
    guard (variableName l x.text && variableName l y.text && x.text != y.text)
    let next ← statements receiver tail rest (l.shadow [x.text,y.text]) (x.text :: y.text :: xs)
    return .letVal "#pair" (← actionValue l receiver xs e)
      (.letVal x.text (.left (.name "#pair")) (.letVal y.text (.right (.name "#pair")) next))
  | _,_,_ => none

def chooseBranch (test : Term) (a b : Step) :=
  Step.either (.require test a) (.require (.negate test) b)

def optionArms : List Arm → Option (Expr × String × Expr)
  | [.mk (.mk (.path ⟨[n],_⟩) _) b _,
     .mk (.mk (.positional ⟨[s],_⟩ [.mk (.path ⟨[x],_⟩) _]) _) a _]
  | [.mk (.mk (.positional ⟨[s],_⟩ [.mk (.path ⟨[x],_⟩) _]) _) a _,
     .mk (.mk (.path ⟨[n],_⟩) _) b _] => do
    guard (s.text == "Some" && n.text == "None")
    return (b,x.text,a)
  | _ => none

/-- Evaluate the scrutinee once. The payload projection is behind the
Some guard. Projecting from None would fault, even for an inhabited type. -/
def optionAction (t : Shape) (e : Term) (absent : Step) (x : String) (present : Step) :=
  let test := Term.casesOnSum (.name "#case") "#none" (.flag false) "#some" (.flag true)
  let payload := Term.casesOnSum (.name "#case") "#none"
    (.pick "#impossible" (.emptySet t) (.flag true)) "#some" (.name "#some")
  Step.letVal "#case" (.ascribe (.sum .bool t) e)
    (chooseBranch test (.letVal x payload present) absent)

def walk (hs : List Helper) (receiver : Bool) : Nat → Layout → List String → Expr → Option Step
  | 0,_,_,_ => none
  | fuel+1,l,xs,e => do
    let visit := walk hs receiver fuel
    let block := fun (b : Block) (ctx : Layout) (ys : List String) =>
      let .mk stmts result _ := b
      statements receiver (fun c zs => visit c zs result) stmts ctx ys
    match e with
    | .mk (.block b) _ => block b l xs
    | .mk (.any bs body) _ =>
      let (ctx,ys,ds) ← if bs.isEmpty then some (l,xs,[]) else iterations expression l receiver xs bs
      let b ← match body with
        | .arms es => do pack Step.either (← es.mapM (visit ctx ys))
        | .block b => block b ctx ys
      return ds.foldr (fun i a => Step.over i.key i.values
        (i.projections.foldr (fun (x,v) t => Step.letVal x v t) a)) b
    | .mk (.match_ scrutinee arms) _ =>
      if let some (a,x,b) := optionArms arms then
        guard (variableName l x)
        let some (.sum .bool t) := hint l scrutinee | none
        let ctx := l.shadow [x]
        let here := {ctx with hints := (x,t) :: ctx.hints.filter (·.1 != x)}
        return optionAction t (← expression l receiver xs none scrutinee)
          (← visit l xs a) x (← visit here (x :: xs) b)
      let cases ← caseLabels l arms
      let rows ← cases.mapM fun (test,b) => do return Step.require test (← visit l xs b)
      return .letVal "#case" (← expression l receiver xs none scrutinee) (← pack Step.either rows)
    | .mk (.if_ cond a (some b)) _ =>
      return chooseBranch (← expression l receiver xs (some .bool) cond) (← block a l xs) (← visit l xs b)
    | .mk (.method (.mk .selfValue _) m args) _ =>
      guard receiver
      invoke l hs xs m.text args
    | .mk (.method (.mk (.path ⟨[x],_⟩) _) m args) _ =>
      guard receiver
      receiverCall l hs xs x.text m.text args
    | _ => return .give (← stateValue l receiver xs e)

def runBlock (l : Layout) (hs : List Helper) (recv : Bool) (state : String) (f : FnItem) :
    Option Helper := do
  guard (f.kind == .action && bare f.ret == some state && f.typeParams.isEmpty && !f.isSpec &&
    (if recv then f.selfParam.map (·.mode) == some .move else f.selfParam.isNone))
  let args ← parameters l f.params
  let .mk stmts tail _ := f.body
  let b ← statements recv (fun ctx ys => walk hs recv 128 ctx ys tail) stmts
    (l.scope f.params args) (args.map Prod.fst)
  return ⟨f.name.text,args,b⟩

/-- Only the requested inline actions and Boolean predicates are roots.
A non-Boolean property outside these requests cannot substitute for an
invariant. Calls require a previously resolved declaration. -/
def resolveInline (items : List Item) (h : Frame.Input)
    (imported : Option (String × Layout) := none) : Except Stop Program := do
  let [s] := items.filterMap (fun
    | .struct s => if s.name.text == h.init.owner.text then some s else none
    | _ => none) | throw .declarations
  let [impl] := items.filterMap (fun | .impl i => some i | _ => none) | throw .declarations
  let fs := impl.items
  let globals := items.filterMap (fun | .fn f => some f | _ => none)
  unless s.typeParams.isEmpty && s.derived.isEmpty && impl.ty.text == s.name.text &&
    impl.tyArgs.isEmpty && impl.typeParams.isEmpty && impl.traitPath.isNone &&
    impl.traitArgs.isEmpty && impl.bounds.isEmpty && distinct (fs.map (·.name.text)) &&
    distinct (globals.map (·.name.text)) && h.init.owner.text == s.name.text &&
    h.next.owner.text == s.name.text && h.init.member.text != h.next.member.text do
    throw .declarations
  let mut l ← environment h items s imported
  let state ← need .declarations (pack Shape.pair (l.columns.map Prod.snd))
  let generated ← need .bounds (stateBounds l s.fields)
  -- Declarations may refer forward. A successful pass removes at least one
  -- pending definition. Only resolveValue can create a direct recursive edge.
  let mut pending := globals
  for _ in globals do
    let mut later := []
    for f in pending do
      if let some decl := resolveValue l false f then
        l := {l with functions := l.functions ++ [decl]}
      else later := f :: later
    if later.isEmpty then break
    if later.length == pending.length then throw (.function (← need .declarations pending.head?).name.text)
    pending := later.reverse
  let ordered ← globals.mapM fun f => need (.function f.name.text) (l.functions.find? (·.key == f.name.text))
  l := {l with functions := ordered}
  for f in fs do
    if f.kind == .fn && f.selfParam.isNone then
      if let some decl := scopedValue l false f then
        let key := l.owner ++ "::" ++ decl.key
        l := {l with functions := l.functions ++ [{decl with key := key}]}
    if f.kind == .fn && f.selfParam.isSome then
      if let some decl := resolveValue l true f then
        l := {l with methods := l.methods ++ [decl]}
  let predicates := l.methods.filterMap fun f =>
    if f.params.isEmpty && f.result == .bool then some (f.key,f.body) else none
  let selected := [h.init.member.text,h.next.member.text]
  let mut helpers := []
  for f in fs do
    if f.kind == .action && f.selfParam.isSome && !selected.contains f.name.text then
      let decl ← need (.action f.name.text) (runBlock l helpers true l.owner f)
      helpers := helpers ++ [decl]
  let read := fun (x : String) (recv : Bool) => do
    let f ← fs.find? (·.name.text == x)
    guard f.params.isEmpty
    return (← runBlock l helpers recv l.owner f).body
  let init ← need (.action h.init.member.text) (read h.init.member.text false)
  let next ← need (.action h.next.member.text) (read h.next.member.text true)
  unless generated.isSome || !h.invs.isEmpty || (h.deadlock && match h.tail with
    | .plain => true | _ => false) do throw .requests
  return ⟨l.owner,state,init,next,helpers,l.functions,predicates,generated,l.constants,l.methods,l.ranges⟩

def resolveSingle (g : Graph) (name : String) (h : Frame.Input) : Except Stop Program := do
  let [f] := g.files | throw .units
  if h.given.isEmpty && h.assumptions.entries.isEmpty then
    let orig ← need .frame (Frame.select g name).toOption
    need .declarations (resolve g orig)
  else resolveInline f.ast.items h

end F0029.Machine
