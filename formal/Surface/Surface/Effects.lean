import Surface.Syntax

/-!
# Effect traits and interfaces resolved to handlers (F0019 S2)

Only local, non-generic `effect` declarations are lifted here. Generic and imported
effects reach Discipline through the Rust exporter's operation marks. Plain traits
remain traits, including when a field holds an `any` instance.

`lower.rs` first replaces each interface of the entry file by the handler the model binds it to
(`spock_types::effects::resolve`), so that checking sees an ordinary file. This is that
substitution, as `effects/visit.rs`'s `Subst` writes it: a one-segment type path with no
arguments, a type argument, and the head of a two-segment value path (`Net::empty()`) are
renamed; patterns, struct literals and type aliases are not.

Not mirrored: the effect checks that run before the substitution (opacity, linearity, commit,
conformance of a handler to its interface) and the typed checks after lowering. Each only
rejects files, so without them `check` accepts a superset of what `lower.rs` accepts, which D0's
one-sided comparison allows; F0019 lists them as a gap.
-/

namespace Surface.Effects

structure Diag where
  file : Option String := none
  span : Span
  msg : String
  deriving Repr, Inhabited

abbrev Subst := List (String × String)

/-- `visit.rs`'s `Subst`: `unwrapAny` also reads `any T` as `T` for each trait `T` of the map
(`traits::lift`). -/
structure Sub where
  map : Subst
  unwrapAny : Bool := false

def renameHead (m : Sub) (p : Path) : Path :=
  match p.segments with
  | h :: t => match m.map.lookup h.text with
    | some n => { p with segments := { h with text := n } :: t }
    | none => p
  | [] => p

set_option linter.unusedVariables false in
mutual
  def tyAt (fuel : Nat) (m : Sub) : TypeExpr → TypeExpr :=
    match fuel with
    | 0 => id
    | fuel + 1 =>
      let ty := tyAt fuel; let block := blockAt fuel; let stmt := stmtAt fuel; let binder := binderAt fuel; let expr := exprAt fuel; let kind := kindAt fuel
      fun
        | .mk (.path p args) sp =>
          let p := if args.isEmpty && p.segments.length == 1 then renameHead m p else p
          .mk (.path p (args.map (ty m))) sp
        | .mk (.anyTrait p []) sp =>
          match p.segments with
          | [n] => if m.unwrapAny && (m.map.lookup n.text).isSome then .mk (.path (renameHead m p) []) sp
                   else .mk (.anyTrait p []) sp
          | _ => .mk (.anyTrait p []) sp
        | .mk (.anyTrait p ts) sp => .mk (.anyTrait p (ts.map (ty m))) sp
        | .mk (.tuple ts) sp => .mk (.tuple (ts.map (ty m))) sp
        | .mk (.fnType ts r) sp => .mk (.fnType (ts.map (ty m)) (ty m r)) sp
        | t@(.mk (.range ..) _) => t

  def blockAt (fuel : Nat) (m : Sub) : Block → Block :=
    match fuel with
    | 0 => id
    | fuel + 1 =>
      let ty := tyAt fuel; let block := blockAt fuel; let stmt := stmtAt fuel; let binder := binderAt fuel; let expr := exprAt fuel; let kind := kindAt fuel
      fun
        | .mk stmts tail sp => .mk (stmts.map (stmt m)) (expr m tail) sp

  def stmtAt (fuel : Nat) (m : Sub) : Stmt → Stmt :=
    match fuel with
    | 0 => id
    | fuel + 1 =>
      let ty := tyAt fuel; let block := blockAt fuel; let stmt := stmtAt fuel; let binder := binderAt fuel; let expr := exprAt fuel; let kind := kindAt fuel
      fun
        | .let_ p t v sp => .let_ p (t.map (ty m)) (expr m v) sp
        | .require c sp => .require (expr m c) sp
        | .requireLet p v sp => .requireLet p (expr m v) sp

  def binderAt (fuel : Nat) (m : Sub) : Binder → Binder :=
    match fuel with
    | 0 => id
    | fuel + 1 =>
      let ty := tyAt fuel; let block := blockAt fuel; let stmt := stmtAt fuel; let binder := binderAt fuel; let expr := exprAt fuel; let kind := kindAt fuel
      fun
        | .mk p (.in_ e) sp => .mk p (.in_ (expr m e)) sp
        | .mk p (.type t) sp => .mk p (.type (ty m t)) sp

  def exprAt (fuel : Nat) (m : Sub) : Expr → Expr :=
    match fuel with
    | 0 => id
    | fuel + 1 =>
      let ty := tyAt fuel; let block := blockAt fuel; let stmt := stmtAt fuel; let binder := binderAt fuel; let expr := exprAt fuel; let kind := kindAt fuel
      fun
        | .mk k sp => .mk (kind m k) sp

  def kindAt (fuel : Nat) (m : Sub) : ExprKind → ExprKind :=
    match fuel with
    | 0 => id
    | fuel + 1 =>
      let ty := tyAt fuel; let block := blockAt fuel; let stmt := stmtAt fuel; let binder := binderAt fuel; let expr := exprAt fuel; let kind := kindAt fuel
      fun
        | .path p => if p.segments.length == 2 then .path (renameHead m p) else .path p
        | .genericPath p ts mem =>
          .genericPath (if p.segments.length == 1 && mem.isSome then renameHead m p else p) (ts.map (ty m)) mem
        | .tuple xs => .tuple (xs.map (expr m))
        | .set xs => .set (xs.map (expr m))
        | .seq xs => .seq (xs.map (expr m))
        | .setOf v bs f => .setOf (expr m v) (bs.map (binder m)) (f.map (expr m))
        | .seqOf v bs f => .seqOf (expr m v) (bs.map (binder m)) (f.map (expr m))
        | .map kvs => .map (kvs.map fun (k, v) => (expr m k, expr m v))
        | .mapOf k v bs => .mapOf (expr m k) (expr m v) (bs.map (binder m))
        | .struct p ts fs b => .struct p ts (fs.map fun (n, v) => (n, v.map (expr m))) (b.map (expr m))
        | .call c args => .call (expr m c) (args.map fun (.mk n v) => .mk n (expr m v))
        | .method r n args => .method (expr m r) n (args.map fun (.mk n v) => .mk n (expr m v))
        | .field b f => .field (expr m b) f
        | .component b i s => .component (expr m b) i s
        | .index b i => .index (expr m b) (expr m i)
        | .unary op e => .unary op (expr m e)
        | .binary op l r => .binary op (expr m l) (expr m r)
        | .range lo hi inc => .range (expr m lo) (expr m hi) inc
        | .if_ c t o => .if_ (expr m c) (block m t) (o.map (expr m))
        | .try_ v => .try_ (expr m v)
        | .guardedMatch s arms => .guardedMatch (expr m s) (arms.map fun (.mk p b sp, g) =>
            (.mk p (expr m b) sp, g.map (expr m)))
        | .lambda style ps r b => .lambda style
            (ps.map fun (.mk p t sp) => .mk p (t.map (ty m)) sp) (r.map (ty m)) (expr m b)
        | .match_ s arms => .match_ (expr m s) (arms.map fun (.mk p b sp) => .mk p (expr m b) sp)
        | .block b => .block (block m b)
        | .within k b => .within k (block m b)
        | .quant q bs b => .quant q (bs.map (binder m)) (block m b)
        | .any bs (.arms xs) => .any (bs.map (binder m)) (.arms (xs.map (expr m)))
        | .any bs (.block b) => .any (bs.map (binder m)) (.block (block m b))
        | .random n s o => .random n (expr m s) (block m o)
        | .closure ps b => .closure (ps.map fun (.mk n t sp) => .mk n (ty m t) sp) (expr m b)
        | k => k
end
def ty (m : Sub) := tyAt checkDepth m
def block (m : Sub) := blockAt checkDepth m
def stmt (m : Sub) := stmtAt checkDepth m
def binder (m : Sub) := binderAt checkDepth m
def expr (m : Sub) := exprAt checkDepth m
def kind (m : Sub) := kindAt checkDepth m

def func (m : Sub) (f : FnItem) : FnItem :=
  { f with params := f.params.map (fun (.mk n t sp) => .mk n (ty m t) sp), ret := ty m f.ret,
           body := block m f.body }

/-- `visit.rs`'s `Subst::file`. -/
def subst (m : Sub) (f : File) : File :=
  { items := f.items.map fun
      | .struct s => .struct { s with
          fields := s.fields.map fun fd => { fd with ty := ty m fd.ty },
          derived := s.derived.map (func m) }
      | .impl i => .impl { i with items := i.items.map (func m) }
      | .trait t => .trait { t with items := t.items.map fun mt =>
          { mt with params := mt.params.map (fun (.mk n t sp) => .mk n (ty m t) sp), ret := ty m mt.ret } }
      | .fn f => .fn (func m f)
      | .const c => .const { c with ty := ty m c.ty }
      | it => it }

/-! ## Hygiene (`effects/hygiene.rs`)

`subst` matches type names by their text. A type parameter that spells an item's name
(`struct Cell<Net> { v: Net }` beside `trait Net`) would be captured, so `renameBound` first
renames such parameters apart, to the name with a prime (`Net'`), which no identifier spells.
A parameter shadows the item it spells, so the renaming keeps the file's meaning. -/

/-- The name an item declares among types and traits. -/
def typeName : Item → Option String
  | .struct s => some s.name.text
  | .type t => some t.name.text
  | .trait t => some t.name.text
  | .interface i => some i.name.text
  | _ => none

/-- Each parameter of `ps` that spells one of `names`, to its fresh name. -/
def clash (names : List String) (ps : List Ident) : Subst :=
  ps.filterMap fun p => if names.contains p.text then some (p.text, p.text ++ "'") else none

def renameParams (s : Subst) (ps : List Ident) : List Ident :=
  ps.map fun p => match s.lookup p.text with
    | some n => { p with text := n }
    | none => p

def payload (m : Sub) : Payload → Payload
  | .none => .none
  | .positional ts => .positional (ts.map (ty m))
  | .named fs => .named (fs.map fun fd => { fd with ty := ty m fd.ty })

def substItem (m : Sub) (it : Item) : Item :=
  match (subst m { items := [it] }).items with
  | [it'] => it'
  | _ => it

/-- `it` with the parameters it binds that spell one of `names` renamed apart. -/
def renameItem (names : List String) : Item → Item
  | .struct s =>
    let m : Sub := { map := clash names s.typeParams }
    substItem m (.struct { s with typeParams := renameParams m.map s.typeParams })
  | .trait t =>
    let m : Sub := { map := clash names t.typeParams }
    substItem m (.trait { t with typeParams := renameParams m.map t.typeParams })
  | .impl i =>
    let m : Sub := { map := clash names i.typeParams }
    substItem m (.impl { i with typeParams := renameParams m.map i.typeParams,
                                traitArgs := i.traitArgs.map (ty m), tyArgs := i.tyArgs.map (ty m) })
  | .type t =>
    let m : Sub := { map := clash names t.typeParams }
    .type { t with
      typeParams := renameParams m.map t.typeParams
      def_ := match t.def_ with
        | .atoms => .atoms
        | .alias a => .alias (ty m a)
        | .variant cs => .variant (cs.map fun c => { c with payload := payload m c.payload }) }
  | it => it

/-- `hygiene::rename_bound`: every type parameter that spells an item's name renamed apart. -/
def renameBound (f : File) : File :=
  let names := f.items.filterMap typeName
  { items := f.items.map (renameItem names) }

/-- Replaces `Self` in a trait method's signature by the trait's name (`traits::self_to`). -/
def selfToAt (name : String) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | n + 1, .mk (.path p args) sp =>
    let p := match args, p.segments with
      | [], [h] => if h.text == "Self" then { p with segments := [{ h with text := name }] } else p
      | _, _ => p
    .mk (.path p (args.map (selfToAt name n))) sp
  | n + 1, .mk (.anyTrait p ts) sp => .mk (.anyTrait p (ts.map (selfToAt name n))) sp
  | n + 1, .mk (.fnType ts r) sp =>
    .mk (.fnType (ts.map (selfToAt name n)) (selfToAt name n r)) sp
  | n + 1, .mk (.tuple ts) sp => .mk (.tuple (ts.map (selfToAt name n))) sp
  | _ + 1, t => t

def selfTo (name : String) : TypeExpr → TypeExpr := selfToAt name checkDepth

/-- `traits::lift`: each effect of the file with no type parameters read as the interface of its
actions, `any T` as `T`, `impl T for H` as `impl H`; `none` when the file declares no such
trait. Type parameters are first renamed apart from the items they spell (`renameBound`). -/
def lift (f : File) : Option File :=
  let effects := f.items.filterMap fun
    | .trait t => if t.keyword == .effect && t.typeParams.isEmpty then some t.name.text else none
    | _ => none
  if effects.isEmpty then none else
  let f := renameBound f
  let items := f.items.map fun
    | .trait t =>
      if t.keyword == .effect && t.typeParams.isEmpty then
        let own := selfTo t.name.text
        .interface { name := t.name, span := t.span, ops := t.items.map fun mt =>
          { name := mt.name, kind := mt.kind, selfParam := mt.selfParam.map (·.span),
            read := mt.selfParam.any (·.mode == .borrow), spec := mt.isSpec,
            params := mt.params.map (fun (.mk n t sp) => .mk n (own t) sp), ret := own mt.ret,
            span := mt.span } }
      else .trait t
    | .impl i =>
      match i.traitArgs, i.traitPath with
      | [], some p => match p.segments with
        | [n] => if effects.contains n.text then .impl { i with traitPath := none } else .impl i
        | _ => .impl i
      | _, _ => .impl i
    | it => it
  some (subst { map := effects.map fun e => (e, e), unwrapAny := true } { items })

def file (m : Sub) (f : File) : File :=
  let ifaces := f.items.filterMap fun | .interface i => some i.name.text | _ => none
  subst m { items := f.items.filterMap fun
      | .interface _ => none
      | .model mo => some (.model { mo with entries := mo.entries.filter fun
          | .type t _ _ _ => !(ifaces.contains ("::".intercalate (t.segments.map (·.text))))
          | _ => true })
      | it => some it }

def models (f : File) : List ModelItem :=
  f.items.filterMap fun | .model m => some m | _ => none

/-- The `type I = H;` entries of `model` (or the only model) and the models it starts from, the
child's winning. -/
def bindings (f : File) (model : Option String) : List (Ident × Ident) :=
  let ms := models f
  let target := match model with
    | some n => ms.find? (·.name.text == n)
    | none => if ms.length == 1 then ms.head? else none
  let rec go (fuel : Nat) (cur : Option ModelItem) (seen : List String) (out : List (Ident × Ident)) :=
    match fuel, cur with
    | 0, _ | _, none => out
    | fuel + 1, some m =>
      if seen.contains m.name.text then out else
      let out := m.entries.foldl (fun out e => match e with
        | e => match e.handler? with
          | some (i, h) => if out.any (·.1.text == i.text) then out else out ++ [(i, h)]
          | none => out) out
      go fuel (m.base.bind fun b => ms.find? (·.name.text == b.text)) (m.name.text :: seen) out
  go (ms.length + 1) target [] []

/-- Resolve local plain trait pins without erasing the trait from its impl or calls.
The checker uses the selected concrete type for values and the trait for dispatch. -/
def resolvePlain (f0 : File) (model : String) (named : Subst) : Except Diag (File × Subst) := do
  let names := f0.items.filterMap fun
    | .trait t => if t.keyword == .trait && t.typeParams.isEmpty then some t.name.text else none
    | _ => none
  if names.isEmpty then return (f0, [])
  let f := renameBound f0
  let pins := (bindings f (some model)).map fun (i, h) => (i.text, h.text)
  let mut chosen : Subst := []
  for name in names do
    let impls := f.items.filterMap fun
      | .impl i => if i.traitArgs.isEmpty && i.traitPath.any (fun p =>
          p.segments.map (·.text) == [name]) then some i.ty else none
      | _ => none
    let target := (named.lookup name).orElse fun _ => pins.lookup name
    match target, impls with
    | some h, _ =>
      unless impls.any (·.text == h) do
        throw { span := default, msg := s!"{h} does not implement {name}" }
      chosen := (name, h) :: chosen
    | none, [h] => chosen := (name, h.text) :: chosen
    | _, _ => pure ()
  let items := f.items.map fun
    | .model mo => .model { mo with entries := mo.entries.filter fun
        | .type ⟨[n], _⟩ _ _ _ => !(names.contains n.text)
        | _ => true }
    | it => it
  return ({ items }, chosen)

/-- `I` or `Map<K, I>` for an interface `I`. -/
def fieldIface (ifaces : List String) : TypeExpr → Option String
  | .mk (.path p []) _ => match p.segments with
    | [n] => if ifaces.contains n.text then some n.text else none
    | _ => none
  | .mk (.path p [_, .mk (.path q []) _]) _ => match p.segments, q.segments with
    | [m], [n] => if m.text == "Map" && ifaces.contains n.text then some n.text else none
    | _, _ => none
  | _ => none

/-- The entry file with each interface replaced by its handler (`effects::resolve`): effect
traits are first read as interfaces (`lift`). Only `type I = H;` entries whose `I` is an
interface bind a handler; any other is a trait pin, which lowering handles. -/
def resolve (f0 : File) (model : Option String) : Except Diag File := do
  -- Trees arrive lifted (ast_dump), so rename here too: `renameBound` is idempotent.
  let f := renameBound ((lift f0).getD f0)
  let ifaces := f.items.filterMap fun | .interface i => some i.name.text | _ => none
  if ifaces.isEmpty then return f0
  let hs := (bindings f model).filter fun (i, _) => ifaces.contains i.text
  let used := f.items.foldl (fun acc it => match it with
    | .struct s => acc ++ s.fields.filterMap (fun fd => fieldIface ifaces fd.ty)
    | _ => acc) []
  for it in f.items do
    if let .interface d := it then
      if used.contains d.name.text && !(hs.any (·.1.text == d.name.text)) then
        let mo := (model.map (s!"model {·}")).getD "the model"
        throw { span := d.name.span,
                msg := s!"{mo} gives no handler for {d.name.text}: write `type {d.name.text} = Handler;`" }
  return file { map := hs.map fun (i, h) => (i.text, h.text) } f

end Surface.Effects
