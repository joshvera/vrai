import ModelResolve

namespace F0029.Machine
open Surface

inductive Stop where
  | frame
  | units
  | declarations
  | constant (name : String)
  | alias (name : String)
  | datatype (name : String)
  | column (name : String)
  | bounds
  | function (name : String)
  | action (name : String)
  | requests
  | evidence
  deriving Repr, BEq

def need (err : Stop) (x : Option α) : Except Stop α :=
  match x with | some a => .ok a | none => .error err

def Layout.scope (l : Layout) (ps : List Param) (args : List (String × Shape)) :=
  {l.inCallable ps with hints := args}

def lookupConstant (l : Layout) (bs : List Frame.Binding) (c : ConstItem) : Option Function := do
  let k := c.name.text
  guard (variableName l k && (l.labels.lookup k).isNone && !l.constants.any (·.key == k))
  let t ← column l c.ty
  let rhs ← match c.value, bs.filter (·.id.text == k) with
    | some e, [] => some e
    | none, [b] => some b.expr
    | _, _ => none
  let value ← expression l false [] (some t) rhs
  return ⟨k,[],t,value⟩

def payloadTest (l : Layout) (value : Term) (c : CtorDecl) : Option (Option Term) := do
  match c.payload with
  | .positional [a,b] =>
    let x ← invariant l 0 (.left value) a
    let y ← invariant l 0 (.right value) b
    return pack Term.conj (x.toList ++ y.toList)
  | .positional [a] => invariant l 0 value a
  | .named [f] => invariant l 0 value f.ty
  | _ => return none

def variantTest (l : Layout) (e : Term) : List CtorDecl → Option (Option Term)
  | [] => none
  | [c] => payloadTest l e c
  | c :: d :: ds => do
    let first ← payloadTest l (.name "#arg") c
    let rest ← variantTest l (.name "#tail") (d :: ds)
    if first.isNone && rest.isNone then return none
    return some (.casesOnSum e "#arg" (first.getD (.flag true)) "#tail" (rest.getD (.flag true)))

def extendTags (l : Layout) (constructors : List (String × Tag)) : Option Layout := do
  let all := constructors ++ l.tags
  guard (distinct (constructors.map Prod.fst))
  guard (distinct (["self","Some","None"] ++ (all.map Prod.fst).eraseDups ++ l.labels.map Prod.fst ++
    l.constants.map Function.key))
  return {l with tags := all}

def choicesFor (l : Layout) (v : TypeItem) (ctors : List CtorDecl) (prefixName : String) : Option Layout := do
  guard (ctors.length ≥ 2)
  let cs ← ctors.mapM fun c => do
    match c.payload with
    | .positional ts =>
      guard (1 ≤ ts.length && ts.length ≤ 2)
      let ps ← ts.mapM (column l)
      return {name := c.name.text,field := none,arg := ← pack Shape.pair ps,inject := id,positional := ps : Tag}
    | _ => tag l.atom l.more c
  let (t,tags) ← alternatives cs
  let key := v.name.text
  let brand := prefixName ++ key
  let constructors := tags.zipIdx.map fun (c,i) =>
    let side := if tags.length == 2 then some (i == 1) else none
    (c.name,{c with owner := key, side := side, inject := Term.brand brand ∘ c.inject})
  let l ← extendTags l constructors
  let check ← variantTest l (.unbrand brand (.name "#variant")) ctors
  return {l with
    variants := (key,.named brand t) :: l.variants,
    payloadChecks := check.toList.map (key,·) ++ l.payloadChecks}

/-- Only explicit aliases of closed nullary variants cross this boundary.
The alias retains the imported brand and the original injections. -/
def importVariant (l dep : Layout) (unit key : String) : Option Layout := do
  let some t@(.named brand _) := dep.variants.lookup key | none
  guard (brand == unit ++ "::" ++ key)
  let cs := dep.tags.filter (·.2.owner == key)
  guard (!cs.isEmpty && cs.all (fun (_,c) => c.field.isNone && c.positional.isEmpty))
  let l ← extendTags l cs
  return {l with variants := (key,t) :: l.variants}

/-- A previously declared auxiliary record is registered under its own
name. Project its fields when generating the enclosing state's bounds. -/
def recordLayout (l : Layout) (r : StructItem) : Option Layout := do
  let key := r.name.text
  let keys := r.fields.map (·.name.text)
  guard (r.typeParams.isEmpty && r.derived.isEmpty && distinct keys)
  let cols ← r.fields.mapM fun f => do return (f.name.text, ← column l f.ty)
  let repr ← pack Shape.pair (cols.map Prod.snd)
  let checks ← r.fields.mapM fun f => do
    let field ← project f.name.text (.unbrand key (.name "#variant")) keys
    invariant l 1 field f.ty
  let bounds := (pack Term.conj (checks.filterMap id)).toList.map (key,·)
  return {l with
    variants := (key,.named key repr) :: l.variants
    records := (key,cols) :: l.records
    payloadChecks := bounds ++ l.payloadChecks}

def environment (h : Frame.Input) (items : List Item) (s : StructItem)
    (imported : Option (String × Layout) := none) (prefixName : String := "") : Except Stop Layout := do
  let atoms := items.filterMap fun
    | .type ⟨k,[],.atoms,_⟩ => some k.text
    | _ => none
  let types := items.filterMap fun | .type t => some t.name.text | _ => none
  let records := items.filterMap fun | .struct r => some r.name.text | _ => none
  let cs := items.filterMap fun | .const c => some c.name.text | _ => none
  unless distinct (["Int","Bool","Nat","Set","Seq","Map","Option","Self"] ++ records ++ types) &&
    distinct (s.fields.map (·.name.text)) && !s.fields.isEmpty &&
    atoms == h.domains.map (·.name.text) && h.domains.all (fun d => !d.labels.isEmpty) &&
    distinct cs && distinct (h.given.map (·.id.text)) &&
    h.given.all (fun b => cs.contains b.id.text) do throw .declarations
  let labels := h.domains.zipIdx.flatMap fun (d,i) => d.labels.zipIdx.map fun (a,j) =>
    (a.text, if i == 0 then Term.atomAt j else .brand d.name.text (.atomAt j))
  unless distinct (labels.map Prod.fst) do throw .declarations
  let mut l : Layout := {
    atom := atoms.headD "", variants := [],owner := s.name.text,outer := none,
    more := h.domains.tail.map (fun d => (d.name.text,d.labels.length)),labels := labels,
    tags := [],fields := s.fields.map (·.name.text)}
  for item in items do
    match item with
    | .type v =>
      let key := v.name.text
      unless v.typeParams.isEmpty do throw (.datatype key)
      match v.def_ with
      | .atoms => pure ()
      | .alias (.mk (.range a b incl) _) =>
        let d ← need (.alias key) (bound l a b incl)
        l := {l with ranges := l.ranges ++ [(key,d)]}
      | .variant cs => l ← need (.datatype key) (choicesFor l v cs prefixName)
      | .alias (.mk (.path ⟨[m,x],_⟩ []) _) =>
        let some (unit,dep) := imported | throw (.alias key)
        unless unit == m.text && x.text == key do throw (.alias key)
        l ← need (.alias key) (importVariant l dep unit key)
      | _ => throw (.alias key)
    | .const c =>
      let f ← need (.constant c.name.text) (lookupConstant l h.given c)
      l := {l with constants := l.constants ++ [f]}
    | .struct r =>
      if r.name.text != s.name.text then l ← need .declarations (recordLayout l r)
    | .impl _ | .fn _ | .model _ | .spec _ => pure ()
    | _ => throw .declarations
  let cols ← s.fields.mapM fun f => do
    let t ← need (.column f.name.text) (column l f.ty)
    return (f.name.text,t)
  return {l with columns := cols}

def scopedValue (l : Layout) (recv : Bool) (f : FnItem) : Option Function := do
  guard (f.kind == .fn && f.typeParams.isEmpty && !f.isSpec && variableName l f.name.text &&
    (if recv then f.selfParam.map (·.mode) == some .move else f.selfParam.isNone))
  let args ← parameters l f.params
  let t ← column l f.ret
  let ctx := l.scope f.params args
  let .mk stmts e _ := f.body
  let (ctx,xs,defs) ← localBindings expression ctx recv (args.map Prod.fst) stmts
  let v ← expression ctx recv xs (some t) e
  return ⟨f.name.text,args,t,defs.foldr (fun (x,a) b => Term.bind x a b) v⟩

/-- Resolve a direct self call with the declaration's own signature.
Stage actuals as usual, pack the receiver and formals into one value,
then unpack in a fresh call frame. Only the inner call sees the stub.
There is no retry after evidence checking or execution. -/
def resolveValue (l : Layout) (recv : Bool) (f : FnItem) : Option Function := do
  if let some p := scopedValue l recv f then return p
  let ps ← parameters l f.params
  let r ← column l f.ret
  let key := if recv then l.owner ++ "::" ++ f.name.text else f.name.text
  let args ← if recv then do
      let state ← pack Shape.pair (l.columns.map Prod.snd)
      some (("self",state) :: ps)
    else some ps
  let keys := args.map Prod.fst
  let ty ← pack Shape.pair (args.map Prod.snd)
  let call := Term.invoke key (← pack Term.join (keys.map Term.name))
  let stub : Function := ⟨f.name.text, ps, r, call⟩
  let ctx := if recv then {l with methods := stub :: l.methods}
             else {l with functions := stub :: l.functions}
  let p ← scopedValue ctx recv f
  let bindings ← keys.mapM fun k => do return (k,← project k (.name "#args") keys)
  let body := bindings.foldr (fun (k,v) b => Term.bind k v b) p.body
  -- As in Pipeline.Surface.Tr.inlineFn, the outer application is inlined. The
  -- first recursive edge consumes one unit of recursion depth.
  return {p with body := .recursive key "#args" ty r body p.body}

end F0029.Machine
