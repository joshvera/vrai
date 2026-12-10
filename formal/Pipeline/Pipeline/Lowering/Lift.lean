import Pipeline.Surface.Diff
import Pipeline.Lowering.Show

/-!
# Spike: spock's IR lifted to Typed TLA, compared with `elabModel`

Unproved prototype for F0020 (lowering validation). `liftModel P` reads the IR program spock's
front end (`lower.rs`) wrote for a model as a Typed TLA model, in the layout `elabModel` uses
(records as right-nested pairs, constructors as `inl`/`inr` ladders, calls inlined, constants
as values). `compare` normalises both sides (alias lets, closed subterms evaluated, binders
renamed in order) and reports the first difference.

The point of the spike is the count: how many corpus models match, and what the rest differ in.
-/

namespace Pipeline.Lowering.Spike

open TypedTLA (Val)
open Pipeline.Surface (IVal back)

abbrev TE := TypedTLA.Expr
abbrev TA := TypedTLA.Action
abbrev IE := SpockIR.Expr

structure LCx where
  prog : SpockIR.Program
  ctx : SpockIR.Ctx
  /-- The recursive functions being lifted, by the name of their `letRec`. -/
  recs : List (Nat × String) := []
  /-- The functions being inlined. -/
  stack : List Nat := []

abbrev L := StateT Nat (Except String)

def fresh (hint : String) : L String := modifyGet fun n => (s!"{hint}%{n}", n + 1)

def fail {α : Type} (m : String) : L α := throw m

/-- A value as a literal, any shape. -/
partial def quoteV : Val → Option TE
  | .bool b => some (.boolLit b)
  | .int n => some (.intLit n)
  | .atom a => some (.atomLit a)
  | .pair a b => do return .pair (← quoteV a) (← quoteV b)
  | .inl v => .inl <$> quoteV v
  | .inr v => .inr <$> quoteV v
  | .set vs => do return Pipeline.setOf (← vs.mapM quoteV)
  | .map es => do
    let es ← es.mapM fun (k, v) => do return (← quoteV k, ← quoteV v)
    return es.foldl (fun m (k, v) => .mapUpdate m k v) .mapEmpty
  | .seq vs => do return Pipeline.Surface.Seq.lit (← vs.mapM quoteV)
  | .bv .. => none

def tyOf : IE → SpockIR.TyId
  | .mk _ t => t

def LCx.ty (c : LCx) (t : SpockIR.TyId) : Option SpockIR.Ty := c.prog.tys[t]?

def LCx.typeDef (c : LCx) (t : SpockIR.TyId) : Option SpockIR.TypeDef :=
  match c.ty t with
  | some (.defn d) => c.prog.types[d]?
  | _ => none

def LCx.arity (c : LCx) (t : SpockIR.TyId) : L Nat :=
  match c.ty t with
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .struct fs, .. } => pure fs.length
    | _ => fail s!"lift: field of non-struct type {t}"
  | some (.tuple ts) => pure ts.length
  | _ => fail s!"lift: field of type {t}"

def LCx.ctors (c : LCx) (t : SpockIR.TypeId) : L Nat :=
  match c.prog.types[t]? with
  | some { kind := .variant cs, .. } => pure cs.length
  | _ => fail s!"lift: constructor of non-variant {t}"

def isSetTy (c : LCx) (t : SpockIR.TyId) : Bool :=
  match c.ty t with | some (.set _) => true | _ => false
def isMapTy (c : LCx) (t : SpockIR.TyId) : Bool :=
  match c.ty t with | some (.map _ _) => true | _ => false
def isSeqTy (c : LCx) (t : SpockIR.TyId) : Bool :=
  match c.ty t with | some (.seq _) => true | _ => false

def lit (c : LCx) (v : IVal) : L TE := do
  match back c.prog v with
  | .ok w => match quoteV w with
    | some e => pure e
    | none => fail "lift: unquotable value"
  | .error e => fail s!"lift: {e}"

def typeDom (c : LCx) (t : SpockIR.TyId) : L TE := do
  match SpockIR.typeVals c.ctx 64 t with
  | .ok vs => lit c (.set vs)
  | .error e => fail s!"lift: type domain {t}: {e.msg}"

abbrev Frame := Array (Option TE)

def Frame.get (σ : Frame) (l : Nat) : L TE :=
  match σ[l]? with
  | some (some e) => pure e
  | _ => fail s!"lift: unbound local {l}"

def Frame.put (σ : Frame) (l : Nat) (e : TE) : Frame :=
  if l < σ.size then σ.set! l (some e) else (σ ++ Array.replicate (l + 1 - σ.size) none).set! l (some e)

def decr : TE → TE
  | .intLit n => .intLit (n - 1)
  | e => .sub e (.intLit 1)

def letsE (ls : List (String × TE)) (b : TE) : TE := ls.foldr (fun (x, e) acc => .letIn x e acc) b
def letsA (ls : List (String × TE)) (b : TA) : TA := ls.foldr (fun (x, e) acc => .letAct x e acc) b

/-- An update path step, with its index lifted. -/
inductive PathL where
  | field (i : Nat)
  | index (k : TE)
  deriving BEq

def LCx.fieldTys (c : LCx) (t : SpockIR.TyId) : List SpockIR.TyId :=
  match c.ty t with
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .struct fs, .. } => fs.map (·.ty)
    | _ => []
  | some (.tuple ts) => ts
  | _ => []

def LCx.elemTy (c : LCx) (t : SpockIR.TyId) : SpockIR.TyId :=
  match c.ty t with
  | some (.map _ v) => v
  | some (.seq e) => e
  | _ => 0

/-- The updates `ups`, in order, applied to `cur` of IR type `t`: updates of fields of a
struct are gathered into one tuple; an index update is a map update. -/
partial def setPathL (c : LCx) (cur : TE) (t : SpockIR.TyId) :
    List (List PathL × TE) → L TE
  | [] => pure cur
  | ups@(([], _) :: _) =>
    ups.foldlM (init := cur) fun acc (p, v) => match p with
      | [] => pure v
      | p => setPathL c acc t [(p, v)]
  | ups@((.index _ :: _, _) :: _) => do
    -- Updates under one key (the same expression) are gathered, in order of first use. The
    -- first key's inner value is read from `cur` itself, as `elab` reads `m[k]` in
    -- `m.update(k, ..)`; later keys read the map with the earlier updates done.
    let keys := ups.foldl (fun ks (p, _) => match p with
      | .index k :: _ => if ks.contains k then ks else ks ++ [k]
      | _ => ks) []
    let others := ups.filter fun (p, _) => !(p.head?.map (fun | .index _ => true | _ => false)).getD false
    if !others.isEmpty then fail "lift: mixed update paths"
    let seq := isSeqTy c t
    keys.foldlM (init := cur) fun acc k => do
      let mine := ups.filterMap fun (p, v) => match p with
        | .index k' :: rest => if k' == k then some (rest, v) else none
        | _ => none
      let read := if seq then TypedTLA.Expr.seqIdx acc k else .mapIdx acc k
      let v ← match mine with
        | [([], v)] => pure v
        | mine => setPathL c read (c.elemTy t) mine
      if seq then
        -- `elab`'s sequence `update`: the slices around the element.
        let q ← fresh "__q"; let i ← fresh "__i"
        return .letIn q acc (.letIn i k (.seqAppend (.seqSlice (.var q) (.intLit 0) (.var i))
          (.seqAppend (Pipeline.Surface.Seq.lit [v])
            (.seqSlice (.var q) (.add (.var i) (.intLit 1)) (.seqLen (.var q))))))
      return .mapUpdate acc k v
  | ups => do
    -- A struct rebuilt: an untouched field is read from the base, bound once (`..base`); an
    -- updated field's inner value is read along the path from `cur`.
    let (bound, wrap) ← match cur with
      | .var _ => pure (cur, id)
      | _ => do let x ← fresh "__base"; pure (TypedTLA.Expr.var x, fun e => TypedTLA.Expr.letIn x cur e)
    let n ← c.arity t
    let tys := c.fieldTys t
    let fields ← (List.range n).mapM fun j => do
      let mine := ups.filterMap fun (p, v) => match p with
        | .field i :: rest => if i == j then some (rest, v) else none
        | _ => none
      if mine.isEmpty then pure (Pipeline.fld j n bound)
      else setPathL c (Pipeline.fld j n cur) (tys.getD j 0) mine
    pure (wrap (Pipeline.tup fields))

/-- Whether `elab` writes the values of the IR type `t` out (`tyDom`): booleans, ranges,
atoms, and the subsets of those. -/
partial def enumerable (c : LCx) (t : SpockIR.TyId) : Bool :=
  match c.ty t with
  | some .bool | some (.range ..) => true
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .atoms _, .. } => true
    | _ => false
  | some (.set e) => enumerable c e
  | _ => false

def setElem (c : LCx) (t : SpockIR.TyId) : SpockIR.TyId :=
  match c.ty t with
  | some (.set e) => e
  | _ => 0

def mapKey (c : LCx) (t : SpockIR.TyId) : SpockIR.TyId :=
  match c.ty t with
  | some (.map k _) => k
  | _ => 0

/-- The values of an enumerable type, as literals. -/
def typeElems (c : LCx) (t : SpockIR.TyId) : L (List TE) := do
  match SpockIR.typeVals c.ctx 64 t with
  | .ok vs => vs.mapM (lit c)
  | .error e => fail s!"lift: type values {t}: {e.msg}"

/-- `s` bound once, for a sugar that mentions it several times. -/
def once (s : TE) (k : TE → TE) : L TE :=
  match s with
  | .var x => pure (k (.var x))
  | s => do let x ← fresh "__s"; pure (.letIn x s (k (.var x)))

/-- Whether constructor `i` of the IR variant matches the pattern, and the payload fields it
binds as `(field, local)`; `none` if it does not match. -/
partial def ctorBinds (i : Nat) : SpockIR.Pattern → Option (Option (List (Nat × Nat)))
  | .wild => some (some [])
  | .ctor _ j args => if i == j then some (args.zipIdx.foldr (fun (p, k) acc => match acc, p with
      | some bs, .bind l => some ((k, l) :: bs)
      | some bs, .wild => some bs
      | _, _ => none) (some [])) else none
  | .or alts => alts.findSome? (ctorBinds i)
  | _ => some none

mutual

partial def liftE (c : LCx) (σ : Frame) : IE → L TE
  | .mk kind ty => do
  match kind with
  | .bool b => pure (.boolLit b)
  | .int n => pure (.intLit n)
  | .atom _ i => pure (.atomLit i)
  | .const k => match c.ctx.consts[k]? with
    | some v => lit c v
    | none => fail s!"lift: constant {k}"
  | .local_ l => Frame.get σ l
  | .field e i => do return Pipeline.fld i (← c.arity (tyOf e)) (← liftE c σ e)
  | .component e i => do return Pipeline.fld i (← c.arity (tyOf e)) (← liftE c σ e)
  | .index m k =>
    if isSeqTy c (tyOf m) then do return .seqIdx (← liftE c σ m) (← liftE c σ k)
    else do return .mapIdx (← liftE c σ m) (← liftE c σ k)
  | .unary .not e => do return .not (← liftE c σ e)
  | .unary .neg e => do
    match e with
    | .mk (.int n) _ => return .intLit (-n)
    | _ => return .sub (.intLit 0) (← liftE c σ e)
  | .binary .eq (.mk (.builtin .len [s]) _) (.mk (.int 0) _) =>
    -- `is_empty`, as `elab` writes it.
    if isSetTy c (tyOf s) then do return .eq (← liftE c σ s) .setEmpty
    else if isMapTy c (tyOf s) then do return .eq (← liftE c σ s) .mapEmpty
    else do return .eq (.seqLen (← liftE c σ s)) (.intLit 0)
  | .binary .ne (.mk (.builtin .len [s]) t) (.mk (.int 0) t') => do
    return .not (← liftE c σ (.mk (.binary .eq (.mk (.builtin .len [s]) t) (.mk (.int 0) t')) ty))
  | .binary op a b => do
    let x ← liftE c σ a
    let y ← liftE c σ b
    match op with
    | .and => pure (.and x y) | .or => pure (.or x y) | .implies => pure (.imp x y)
    | .eq => pure (.eq x y) | .ne => pure (.not (.eq x y))
    | .lt => pure (.lt x y) | .gt => pure (.lt y x) | .ge => pure (.le y x)
    | .le | .subset =>
      if isSetTy c (tyOf a) then do
        let s ← fresh "__s"; let v ← fresh "__x"
        pure (.letIn s y (.forallIn v x (.mem (.var v) (.var s))))
      else pure (.le x y)
    | .add => pure (.add x y) | .mul => pure (.mul x y) | .div => pure (.div x y)
    | .rem => pure (.mod x y)
    | .sub => pure (if isSetTy c ty then .setDiff x y else .sub x y)
    | .union => pure (.setUnion x y) | .intersect => pure (.setInter x y)
    | .diff => pure (.setDiff x y)
    | .mem => pure (if isMapTy c (tyOf b) then .mem x (.mapDom y) else .mem x y)
    | .concat => pure (.seqAppend x y)
  | .builtin b args => do
    let xs ← args.mapM (liftE c σ)
    match b, xs with
    | .keys, [m] => pure (.mapDom m)
    | .hasKey, [m, k] => pure (.mem k (.mapDom m))
    | .rangeSet, [a, b] => pure (.rangeSet a b)
    | .rangeSetExcl, [a, b] => pure (.rangeSet a (decr b))
    | .maps, [d, r] => pure (Pipeline.Surface.Sets.maps d r)
    | .subsets, [s] => pure (Pipeline.Surface.Sets.powerset s)
    | .unionAll, [s] => pure (Pipeline.Surface.Sets.bigUnion s)
    | .push, [s, x] => pure (Pipeline.Surface.Seq.push s x)
    | .head, [s] => pure (.head s)
    | .elements, [s] => do
      pure (Pipeline.Surface.Seq.elems (← fresh "__a") (← fresh "__i") s)
    | .tail, [s] => pure (.tail s)
    | .slice, [s, a, b] => pure (.seqSlice s a b)
    | .len, [s] => do
      let t := (args.head?.map tyOf).getD 0
      if isSeqTy c t then pure (.seqLen s)
      else
        let (s, et) := if isMapTy c t then (TypedTLA.Expr.mapDom s, mapKey c t) else (s, setElem c t)
        if enumerable c et then do
          let elems ← typeElems c et
          once s (Pipeline.Surface.cardOf elems)
        else pure (Pipeline.Surface.Sets.card s)
    | .min, [s] => do
      let x ← fresh "__x"; let y ← fresh "__y"
      once s fun s => .choose x s (.forallIn y s (.le (.var x) (.var y)))
    | .max, [s] => do
      let x ← fresh "__x"; let y ← fresh "__y"
      once s fun s => .choose x s (.forallIn y s (.le (.var y) (.var x)))
    | b, _ => fail s!"lift: builtin {repr b}"
  | .call f args => do
    let some fn := c.prog.fns[f]? | fail s!"lift: no function {f}"
    let xs ← args.mapM (liftE c σ)
    if let some F := c.recs.lookup f then return .call F (Pipeline.tup xs)
    if c.stack.contains f then
      -- `elab`: a call of a function inside its own inlined body is a `letRec` of the body
      -- around this call, taking the arguments as one tuple.
      let F ← fresh fn.name
      let x ← fresh "__args"
      let names ← (List.range xs.length).mapM fun _ => fresh (fn.name ++ ".p")
      let σ' := (names.zip (List.range names.length)).foldl
        (fun σ (x, i) => Frame.put σ i (.var x)) (Array.replicate fn.locals.length none)
      let body ← liftE { c with recs := (f, F) :: c.recs } σ' fn.body
      let unpack := names.zipIdx.map fun (y, i) => (y, Pipeline.fld i names.length (.var x))
      return .letRec F x (letsE unpack body) (.call F (Pipeline.tup xs))
    let names ← (List.range xs.length).mapM fun _ => fresh (fn.name ++ ".p")
    let σ' := (names.zip (List.range names.length)).foldl
      (fun σ (x, i) => Frame.put σ i (.var x)) (Array.replicate fn.locals.length none)
    let body ← liftE { c with stack := f :: c.stack } σ' fn.body
    pure (letsE (names.zip xs) body)
  | .ite a t e => do return .ite (← liftE c σ a) (← liftE c σ t) (← liftE c σ e)
  | .let_ l v b => do
    let x ← fresh "let"
    return .letIn x (← liftE c σ v) (← liftE c (Frame.put σ l (.var x)) b)
  | .struct _ fs => do return Pipeline.tup (← fs.mapM (liftE c σ))
  | .ctor t i args => do
    let n ← c.ctors t
    return Pipeline.Surface.inject i n (Pipeline.Surface.payloadOf (← args.mapM (liftE c σ)))
  | .tuple es => do return Pipeline.tup (← es.mapM (liftE c σ))
  | .set es => do return Pipeline.setOf (← es.mapM (liftE c σ))
  | .seq es => do return Pipeline.Surface.Seq.lit (← es.mapM (liftE c σ))
  | .map es => do
    let es ← es.mapM fun (k, v) => do return (← liftE c σ k, ← liftE c σ v)
    return es.foldl (fun m (k, v) => .mapUpdate m k v) .mapEmpty
  | .update base ups => do
    let b ← liftE c σ base
    let ups ← ups.mapM fun (p, v) => do return (← liftPath c σ p, ← liftE c σ v)
    setPathL c b (tyOf base) ups
  | .quant ex bs body => do
    let (σ', binds) ← liftBinders c σ bs
    let body ← liftE c σ' body
    return binds.foldr (fun (x, d) acc => if ex then .existsIn x d acc else .forallIn x d acc) body
  | .choose l d body => do
    let (σ', binds) ← liftBinders c σ [(l, d)]
    let [(x, dom)] := binds | fail "lift: choose"
    return .choose x dom (← liftE c σ' body)
  | .setOf [(l, d)] filter value => do
    let (σ', binds) ← liftBinders c σ [(l, d)]
    let [(x, dom)] := binds | fail "lift: setOf"
    let p ← match filter with
      | some f => liftE c σ' f
      | none => pure (.boolLit true)
    return .comp x dom p (← liftE c σ' value)
  | .setOf bs filter value => do
    -- `elab`'s `elabUnion`: the binders before the last unrolled where their element type
    -- is written out, a union of comprehensions otherwise.
    let rec go (σ : Frame) : List (SpockIR.LocalId × SpockIR.Domain) → L TE
      | [] => fail "lift: setOf"
      | [(l, d)] => do
        let (σ', binds) ← liftBinders c σ [(l, d)]
        let [(x, dom)] := binds | fail "lift: setOf"
        let p ← match filter with
          | some f => liftE c σ' f
          | none => pure (.boolLit true)
        return .comp x dom p (← liftE c σ' value)
      | (l, d) :: rest => do
        let et := match d with
          | .set e => setElem c (tyOf e)
          | .type t => t
          | .seq e => c.elemTy (tyOf e)
        let typed := d matches .type _
        let (σ', binds) ← liftBinders c σ [(l, d)]
        let [(x, dom)] := binds | fail "lift: setOf"
        let inner ← go σ' rest
        if !enumerable c et then
          return Pipeline.Surface.Sets.bigUnion (.comp x dom (.boolLit true) inner)
        let elems ← typeElems c et
        let dv ← fresh "__d"
        let parts := elems.map fun e =>
          let part := TypedTLA.Expr.letIn x e inner
          if typed then part else .ite (.mem e (.var dv)) part .setEmpty
        let u := parts.foldr (fun p acc => .setUnion p acc) .setEmpty
        return if typed then u else .letIn dv dom u
    go σ bs
  | .mapOf l d v => do
    let (σ', binds) ← liftBinders c σ [(l, d)]
    let [(x, dom)] := binds | fail "lift: mapOf"
    return .mapOf x dom (← liftE c σ' v)
  | .sumOf [(l, d)] v => do
    -- `elab`: a sum over a closed set, written out.
    let dv ← match d with
      | .set e => pure (SpockIR.eval c.ctx SpockIR.maxDepth (SpockIR.Env.new 256) e)
      | .type t => pure (SpockIR.typeVals c.ctx 64 t >>= fun vs => pure (.set vs))
      | .seq _ => fail "lift: sum over a sequence"
    let .ok (.set vs) := dv | fail "lift: sum over a set that is not closed"
    let elems ← vs.mapM (lit c)
    let x ← fresh "sum"
    let body ← liftE c (Frame.put σ l (.var x)) v
    return elems.foldr (fun e acc => .add (.letIn x e body) acc) (.intLit 0)
  | .sumOf .. => fail "lift: sum with several binders"
  | .seqOf .. => fail "lift: seq comprehension"
  | .enabled a args => do
    let act ← liftCall c σ a args TypedTLA.Action.ret
    return Pipeline.Surface.enabledOf act
  | .match_ scrut arms => do
    let sv ← liftE c σ scrut
    match c.typeDef (tyOf scrut) with
    | some { kind := .variant cs, .. } =>
      let n := cs.length
      let flat ← (List.range n).mapM fun i => do
        match arms.findSome? fun (p, b) => (ctorBinds i p).map (·, b) with
        | some (some binds, body) =>
          let m := (cs[i]?.map (·.fields.length)).getD 0
          let pv ← fresh "__p"
          let names ← binds.mapM fun _ => fresh "pat"
          let σ' := (binds.zip names).foldl (fun σ ((_, l), x) => Frame.put σ l (.var x)) σ
          let b ← liftE c σ' body
          let b := (binds.zip names).foldr (fun ((j, _), x) acc =>
            TypedTLA.Expr.letIn x (Pipeline.fld j m (.var pv)) acc) b
          pure (some (if binds.isEmpty then "_" else pv, b))
        | _ => pure none
      if flat.all (·.isSome) then
        let tmp ← fresh "__m"
        return Pipeline.Surface.matchChain tmp sv (flat.filterMap id)
      else fail "lift: match with nested patterns"
    | _ => fail "lift: match on a non-variant"
  | .bitvec _ => fail "lift: bit vector"

partial def liftPath (c : LCx) (σ : Frame) : List SpockIR.PathStep → L (List PathL)
  | [] => pure []
  | .field i :: rest => do return .field i :: (← liftPath c σ rest)
  | .component i :: rest => do return .field i :: (← liftPath c σ rest)
  | .index k :: rest => do return .index (← liftE c σ k) :: (← liftPath c σ rest)

partial def liftBinders (c : LCx) (σ : Frame) :
    List (SpockIR.LocalId × SpockIR.Domain) → L (Frame × List (String × TE))
  | [] => pure (σ, [])
  | (l, d) :: rest => do
    let dom ← match d with
      | .set e => liftE c σ e
      | .type t => typeDom c t
      | .seq _ => fail "lift: sequence domain"
    let x ← fresh "b"
    let (σ', more) ← liftBinders c (Frame.put σ l (.var x)) rest
    return (σ', (x, dom) :: more)

/-- `a(args)` inlined, each step going on with `k`. -/
partial def liftCall (c : LCx) (σ : Frame) (a : SpockIR.ActionId) (args : List IE)
    (k : TE → TA) : L TA := do
  let some act := c.prog.actions[a]? | fail s!"lift: no action {a}"
  let xs ← args.mapM (liftE c σ)
  let names ← (List.range xs.length).mapM fun _ => fresh (act.name ++ ".p")
  let σ' := (names.zip (List.range names.length)).foldl
    (fun σ (x, i) => Frame.put σ i (.var x)) (Array.replicate act.locals.length none)
  let body ← liftS c σ' k act.body
  return letsA (names.zip xs) body

partial def liftS (c : LCx) (σ : Frame) (k : TE → TA) : SpockIR.Step → L TA
  | .yield e => do return k (← liftE c σ e)
  | .stop => pure (.any [])
  | .let_ l v s => do
    let x ← fresh "let"
    return .letAct x (← liftE c σ v) (← liftS c (Frame.put σ l (.var x)) k s)
  | .oneOf l (.set (.mk (.builtin .maps [dom, rng]) mt)) s => do
    -- `elab`: one choice from the range per key of a closed domain, then the map.
    let d ← liftE c σ dom
    let r ← liftE c σ rng
    let x ← fresh "maps"
    let rest ← liftS c (Frame.put σ l (.var x)) k s
    match SpockIR.eval c.ctx SpockIR.maxDepth (SpockIR.Env.new 256) dom with
    | .ok (.set keys) =>
      if keys.length == 0 && false then fail "" else
      let keys ← keys.mapM (lit c)
      let picks ← keys.mapM fun _ => fresh "pick"
      let m := (keys.zip picks).foldl (fun m (kk, p) => TypedTLA.Expr.mapUpdate m kk (.var p)) .mapEmpty
      return picks.foldr (fun p acc => .oneOf p r acc) (.letAct x m rest)
    | _ =>
      let _ := mt
      return .oneOf x (Pipeline.Surface.Sets.maps d r) rest
  | .oneOf l d s => do
    let (σ', binds) ← liftBinders c σ [(l, d)]
    let [(x, dom)] := binds | fail "lift: oneOf"
    return .oneOf x dom (← liftS c σ' k s)
  | .any bs => do return .any (← bs.mapM (liftS c σ k))
  | .ite cnd t .stop => do return .req (← liftE c σ cnd) (← liftS c σ k t)
  | .ite cnd t e => do
    let x ← liftE c σ cnd
    return .any [.req x (← liftS c σ k t), .req (.not x) (← liftS c σ k e)]
  | .bind l a args s => do
    let x ← fresh "bind"
    let rest ← liftS c (Frame.put σ l (.var x)) k s
    liftCall c σ a args fun v => .letAct x v rest
  | .match_ scrut arms => do
    let sv ← fresh "__s"
    let s ← liftE c σ scrut
    match c.typeDef (tyOf scrut) with
    | some { kind := .variant cs, .. } =>
      let n := cs.length
      let armOf (i : Nat) : Option (Option (List (Nat × Nat)) × SpockIR.Step) := arms.findSome? fun (p, b) => (ctorBinds i p).map (·, b)
      let live := (List.range n).filter fun i => match armOf i with
        | some (_, .stop) => false
        | _ => true
      if let [i] := live then
        if let some (some binds, body) := armOf i then
          -- `require let C(..) = s`, as `elab` writes it.
          let m := (cs[i]?.map (·.fields.length)).getD 0
          let pv ← fresh "__p"
          let tmp ← fresh "__m"
          let names ← binds.mapM fun _ => fresh "pat"
          let σ' := (binds.zip names).foldl (fun σ ((_, l), x) => Frame.put σ l (.var x)) σ
          let b ← liftS c σ' k body
          let lets := (binds.zip names).map fun ((j, _), x) => (x, Pipeline.fld j m (.var pv))
          let lets := if lets.isEmpty then [] else (pv, Pipeline.Surface.payloadAt tmp pv n i (.var sv)) :: lets
          let cond := if n == 1 then TypedTLA.Expr.boolLit true else Pipeline.Surface.isCtor tmp n i (.var sv)
          return .letAct sv s (.req cond (letsA lets b))
      let branches ← (List.range n).mapM fun i => do
        match arms.findSome? fun (p, b) => (ctorBinds i p).map (·, b) with
        | some (some binds, body) =>
          let m := (cs[i]?.map (·.fields.length)).getD 0
          let pv ← fresh "__p"
          let tmp ← fresh "__m"
          let names ← binds.mapM fun _ => fresh "pat"
          let σ' := (binds.zip names).foldl (fun σ ((_, l), x) => Frame.put σ l (.var x)) σ
          let b ← liftS c σ' k body
          let b := (binds.zip names).foldr (fun ((j, _), x) acc =>
            TypedTLA.Action.letAct x (Pipeline.fld j m (.var pv)) acc) b
          let b := if binds.isEmpty then b else
            .letAct pv (Pipeline.Surface.payloadAt tmp pv n i (.var sv)) b
          pure (TypedTLA.Action.req (Pipeline.Surface.isCtor tmp n i (.var sv)) b)
        | _ => fail "lift: match step with nested patterns"
      return .letAct sv s (.any branches)
    | _ => fail "lift: match step on a non-variant"
  | .random .. => fail "lift: random"

end

/-- The ranges a value of IR type `t` must lie in, as `elab`'s `tyOk` writes them. -/
partial def tyOkIR (c : LCx) (depth : Nat) (t : SpockIR.TyId) (v : TE) : L (Option TE) := do
  let x := s!"type_ok.{depth}"
  let fields (ts : List SpockIR.TyId) : L (Option TE) := do
    let ps ← ts.zipIdx.mapM fun (t, i) => tyOkIR c (depth + 1) t (Pipeline.fld i ts.length v)
    match ps.filterMap id with
    | [] => pure none
    | ps => pure (some (Pipeline.ands ps))
  match c.ty t with
  | some (.range lo hi) => match c.ctx.consts[lo]?, c.ctx.consts[hi]? with
    | some l, some h => return some (.mem v (.rangeSet (← lit c l) (← lit c h)))
    | _, _ => fail "lift: range bounds"
  | some (.set e) => return (← tyOkIR c (depth + 1) e (.var x)).map (.forallIn x v ·)
  | some (.map k w) =>
    match (← [tyOkIR c (depth + 1) k (.var x), tyOkIR c (depth + 1) w (.mapIdx v (.var x))].mapM id).filterMap id with
    | [] => return none
    | ps => return some (.forallIn x (.mapDom v) (Pipeline.ands ps))
  | some (.seq e) =>
    return (← tyOkIR c (depth + 1) e (.var x)).map
      (.forallIn x (Pipeline.Surface.Seq.elems s!"type_ok.s{depth}" s!"type_ok.i{depth}" v) ·)
  | some (.tuple ts) => fields ts
  | some (.defn d) => match c.prog.types[d]? with
    | some { kind := .struct fs, .. } => fields (fs.map (·.ty))
    | some { kind := .variant cs, .. } =>
      let pv := s!"type_ok.p{depth}"
      let ps ← cs.mapM fun ct => do
        let fs ← ct.fields.zipIdx.mapM fun (f, j) =>
          tyOkIR c (depth + 1) f.ty (Pipeline.fld j ct.fields.length (.var pv))
        pure (fs.filterMap id)
      if ps.all (·.isEmpty) then return none
      return some (Pipeline.Surface.matchChain s!"type_ok.m{depth}" v (ps.map fun fs =>
        if fs.isEmpty then ("_", .boolLit true) else (pv, Pipeline.ands fs)))
    | _ => return none
  | _ => return none

end Pipeline.Lowering.Spike
