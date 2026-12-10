import Surface.Syntax

/-!
# Interfaces resolved to handlers (F0019 S2)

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

def renameHead (m : Subst) (p : Path) : Path :=
  match p.segments with
  | h :: t => match m.lookup h.text with
    | some n => { p with segments := { h with text := n } :: t }
    | none => p
  | [] => p

mutual
  partial def ty (m : Subst) : TypeExpr → TypeExpr
    | .mk (.path p args) sp =>
      let p := if args.isEmpty && p.segments.length == 1 then renameHead m p else p
      .mk (.path p (args.map (ty m))) sp
    | .mk (.tuple ts) sp => .mk (.tuple (ts.map (ty m))) sp
    | t@(.mk (.range ..) _) => t

  partial def block (m : Subst) : Block → Block
    | .mk stmts tail sp => .mk (stmts.map (stmt m)) (expr m tail) sp

  partial def stmt (m : Subst) : Stmt → Stmt
    | .let_ p t v sp => .let_ p (t.map (ty m)) (expr m v) sp
    | .require c sp => .require (expr m c) sp
    | .requireLet p v sp => .requireLet p (expr m v) sp

  partial def binder (m : Subst) : Binder → Binder
    | .mk p (.in_ e) sp => .mk p (.in_ (expr m e)) sp
    | .mk p (.type t) sp => .mk p (.type (ty m t)) sp

  partial def expr (m : Subst) : Expr → Expr
    | .mk k sp => .mk (kind m k) sp

  partial def kind (m : Subst) : ExprKind → ExprKind
    | .path p => if p.segments.length == 2 then .path (renameHead m p) else .path p
    | .tuple xs => .tuple (xs.map (expr m))
    | .set xs => .set (xs.map (expr m))
    | .seq xs => .seq (xs.map (expr m))
    | .setOf v bs f => .setOf (expr m v) (bs.map (binder m)) (f.map (expr m))
    | .seqOf v bs f => .seqOf (expr m v) (bs.map (binder m)) (f.map (expr m))
    | .map kvs => .map (kvs.map fun (k, v) => (expr m k, expr m v))
    | .mapOf k v bs => .mapOf (expr m k) (expr m v) (bs.map (binder m))
    | .struct p fs b => .struct p (fs.map fun (n, v) => (n, v.map (expr m))) (b.map (expr m))
    | .call c args => .call (expr m c) (args.map fun (.mk n v) => .mk n (expr m v))
    | .method r n args => .method (expr m r) n (args.map fun (.mk n v) => .mk n (expr m v))
    | .field b f => .field (expr m b) f
    | .component b i s => .component (expr m b) i s
    | .index b i => .index (expr m b) (expr m i)
    | .unary op e => .unary op (expr m e)
    | .binary op l r => .binary op (expr m l) (expr m r)
    | .range lo hi inc => .range (expr m lo) (expr m hi) inc
    | .if_ c t o => .if_ (expr m c) (block m t) (o.map (expr m))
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

def func (m : Subst) (f : FnItem) : FnItem :=
  { f with params := f.params.map (fun (.mk n t sp) => .mk n (ty m t) sp), ret := ty m f.ret,
           body := block m f.body }

def file (m : Subst) (f : File) : File :=
  { items := f.items.filterMap fun
      | .interface _ => none
      | .model mo => some (.model { mo with entries := mo.entries.filter fun
          | .handler .. => false
          | _ => true })
      | .struct s => some (.struct { s with
          fields := s.fields.map fun fd => { fd with ty := ty m fd.ty },
          derived := s.derived.map (func m) })
      | .impl i => some (.impl { i with items := i.items.map (func m) })
      | .fn f => some (.fn (func m f))
      | .const c => some (.const { c with ty := ty m c.ty })
      | it => some it }

def models (f : File) : List ModelItem :=
  f.items.filterMap fun | .model m => some m | _ => none

/-- The `type I = H;` entries of `model` (or the only model) and the models it starts from, the
child's winning. -/
partial def bindings (f : File) (model : Option String) : List (Ident × Ident) :=
  let ms := models f
  let target := match model with
    | some n => ms.find? (·.name.text == n)
    | none => if ms.length == 1 then ms.head? else none
  let rec go (cur : Option ModelItem) (seen : List String) (out : List (Ident × Ident)) :=
    match cur with
    | none => out
    | some m =>
      if seen.contains m.name.text then out else
      let out := m.entries.foldl (fun out e => match e with
        | .handler i h _ => if out.any (·.1.text == i.text) then out else out ++ [(i, h)]
        | _ => out) out
      go (m.base.bind fun b => ms.find? (·.name.text == b.text)) (m.name.text :: seen) out
  go target [] []

/-- `I` or `Map<K, I>` for an interface `I`. -/
def fieldIface (ifaces : List String) : TypeExpr → Option String
  | .mk (.path p []) _ => match p.segments with
    | [n] => if ifaces.contains n.text then some n.text else none
    | _ => none
  | .mk (.path p [_, .mk (.path q []) _]) _ => match p.segments, q.segments with
    | [m], [n] => if m.text == "Map" && ifaces.contains n.text then some n.text else none
    | _, _ => none
  | _ => none

/-- The entry file with each interface replaced by its handler. -/
def resolve (f : File) (model : Option String) : Except Diag File := do
  let ifaces := f.items.filterMap fun | .interface i => some i.name.text | _ => none
  let hs := bindings f model
  if ifaces.isEmpty then
    match hs.head? with
    | some (i, _) => throw { span := i.span, msg := s!"{i.text} is not an interface" }
    | none => return f
  for (i, _) in hs do
    unless ifaces.contains i.text do
      throw { span := i.span, msg := s!"{i.text} is not an interface" }
  let used := f.items.foldl (fun acc it => match it with
    | .struct s => acc ++ s.fields.filterMap (fun fd => fieldIface ifaces fd.ty)
    | _ => acc) []
  for it in f.items do
    if let .interface d := it then
      if used.contains d.name.text && !(hs.any (·.1.text == d.name.text)) then
        let mo := (model.map (s!"model {·}")).getD "the model"
        throw { span := d.name.span,
                msg := s!"{mo} gives no handler for {d.name.text}: write `type {d.name.text} = Handler;`" }
  return file (hs.map fun (i, h) => (i.text, h.text)) f

end Surface.Effects
