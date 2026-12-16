import Surface.Effects
import Surface.Pure
import Pipeline.Surface.Ast

/-!
# One syntax tree: `elab`'s tree as `check`'s, without spans (F0019 S4a)

`check` (`formal/Surface`) reads `Surface.File`, the parser's tree with spans, as
`spock/crates/spock_types/examples/ast_dump.rs` writes it. `elab` reads
`Pipeline.Surface.File`, the same tree without spans, which `tools/spock/ast_dump.rs` writes
after `spock_types::lift_effect_traits`. `erase` is that second tree as a function of the
first: `Surface.Pure.read` and `Surface.Effects.lift` (the Lean ports of the two rewrites
`lift_effect_traits` runs; where the pure-trait desugar errs, both leave the pure traits in
place), then spans and the
parts `elab` does not read dropped. Where `tools/spock/ast_dump.rs` writes `Unsupported`
(`any T`, a turbofish path, a generic type binding, a trait, an interface with reads), `erase`
errs, as `Pipeline.Surface.decodeFile` does on that tag.

`erase` is total and structural, so statements about `check f` and `elab (erase f)` are about
one tree. `pipeline erasediff` compares it with the decoder on the corpus.
-/

namespace SurfaceErase

open Surface (Ident)

abbrev E := Except String

def ident (i : Ident) : String := i.text

def path (p : Surface.Path) : List String := p.segments.map ident

def unaryOp : Surface.UnaryOp → Pipeline.Surface.UnaryOp
  | .not => .not
  | .neg => .neg

def binaryOp : Surface.BinaryOp → Pipeline.Surface.BinaryOp
  | .implies => .implies | .or => .or | .and => .and | .eq => .eq | .ne => .ne | .lt => .lt
  | .le => .le | .gt => .gt | .ge => .ge | .in_ => .in_ | .union => .union
  | .intersect => .intersect | .xor => .xor | .shl => .shl | .shr => .shr | .add => .add
  | .sub => .sub | .concat => .concat | .mul => .mul | .div => .div | .rem => .rem

def quant : Surface.Quant → Pipeline.Surface.Quant
  | .all => .all | .exists_ => .exists_ | .choose => .choose | .sum => .sum

def fnKind : Surface.FnKind → Pipeline.Surface.FnKind
  | .fn => .fn | .action => .action

mutual
  def pattern : Surface.Pattern → Pipeline.Surface.Pattern
    | .mk k _ => patternKind k
  def patternKind : Surface.PatternKind → Pipeline.Surface.Pattern
    | .wild => .wild
    | .path p => .path (path p)
    | .int n => .int n
    | .bitVec s => .bitvec s
    | .bool b => .bool b
    | .positional p ps => .positional (path p) (patterns ps)
    | .named p fs rest => .named (path p) (patFields fs) rest
    | .tuple ps => .tuple (patterns ps)
    | .or ps => .or (patterns ps)
  def patterns : List Surface.Pattern → List Pipeline.Surface.Pattern
    | [] => []
    | p :: ps => pattern p :: patterns ps
  def patFields : List (Ident × Option Surface.Pattern) → List (String × Option Pipeline.Surface.Pattern)
    | [] => []
    | (n, none) :: fs => (ident n, none) :: patFields fs
    | (n, some p) :: fs => (ident n, some (pattern p)) :: patFields fs
end

mutual
  def typeExpr : Surface.TypeExpr → E Pipeline.Surface.TypeExpr
    | .mk k _ => typeExprKind k
  def typeExprKind : Surface.TypeExprKind → E Pipeline.Surface.TypeExpr
    | .path p args => return .path (path p) (← typeExprs args)
    | .fnType .. => throw "Unsupported: function type"
    | .anyTrait .. => throw "Unsupported: any Trait"
    | .tuple ts => return .tuple (← typeExprs ts)
    | .range lo hi incl => return .range (← expr lo) (← expr hi) incl
  def typeExprs : List Surface.TypeExpr → E (List Pipeline.Surface.TypeExpr)
    | [] => return []
    | t :: ts => return (← typeExpr t) :: (← typeExprs ts)
  def optTypeExpr : Option Surface.TypeExpr → E (Option Pipeline.Surface.TypeExpr)
    | none => return none
    | some t => return some (← typeExpr t)
  def expr : Surface.Expr → E Pipeline.Surface.Expr
    | .mk k _ => exprKind k
  def exprs : List Surface.Expr → E (List Pipeline.Surface.Expr)
    | [] => return []
    | e :: es => return (← expr e) :: (← exprs es)
  def optExpr : Option Surface.Expr → E (Option Pipeline.Surface.Expr)
    | none => return none
    | some e => return some (← expr e)
  def pairs : List (Surface.Expr × Surface.Expr) → E (List (Pipeline.Surface.Expr × Pipeline.Surface.Expr))
    | [] => return []
    | (k, v) :: ps => return (← expr k, ← expr v) :: (← pairs ps)
  def structFields : List (Ident × Option Surface.Expr) →
      E (List (String × Option Pipeline.Surface.Expr))
    | [] => return []
    | (n, v) :: fs => return (ident n, ← optExpr v) :: (← structFields fs)
  def exprKind : Surface.ExprKind → E Pipeline.Surface.Expr
    | .bool b => return .bool b
    | .int n => return .int n
    | .floatLit _ => throw "Unsupported: float literal"
    | .charLit _ => throw "Unsupported: char literal"
    | .strLit _ => throw "Unsupported: string literal"
    | .bitVec s => return .bitvec s
    | .path p => return .path (path p)
    | .genericPath .. => throw "Unsupported: turbofish path"
    | .selfValue => return .selfValue
    | .hole => return .hole
    | .tuple es => return .tuple (← exprs es)
    | .set es => return .set (← exprs es)
    | .setOf v bs f => return .setOf (← expr v) (← binders bs) (← optExpr f)
    | .map ps => return .map (← pairs ps)
    | .mapOf k v bs => return .mapOf (← expr k) (← expr v) (← binders bs)
    | .seq es => return .seq (← exprs es)
    | .seqOf v bs f => return .seqOf (← expr v) (← binders bs) (← optExpr f)
    | .struct p _ fs b => return .struct (path p) (← structFields fs) (← optExpr b)
    | .call c args => return .call (← expr c) (← argList args)
    | .method r m args => return .method (← expr r) (ident m) (← argList args)
    | .field b f => return .field (← expr b) (ident f)
    | .component b i _ => return .component (← expr b) i
    | .index b i => return .index (← expr b) (← expr i)
    | .unary op e => return .unary (unaryOp op) (← expr e)
    | .binary op l r => return .binary (binaryOp op) (← expr l) (← expr r)
    | .range lo hi incl => return .range (← expr lo) (← expr hi) incl
    | .if_ c t o => return .if_ (← expr c) (← block t) (← optExpr o)
    | .guardedMatch .. => throw "Unsupported: guarded match"
    | .try_ .. => throw "Unsupported: try expression"
    | .lambda _ ps none b => return .closure (← closureParams ps) (← expr b)
    | .lambda _ _ (some _) _ => throw "Unsupported: closure return type"
    | .match_ s arms => return .match_ (← expr s) (← armList arms)
    | .block b => return .block (← block b)
    | .within n b => return .within n (← block b)
    | .quant q bs b => return .quant (quant q) (← binders bs) (← block b)
    | .any bs body => return .any (← binders bs) (← anyBody body)
    | .random n s o => return .random (ident n) (← expr s) (← block o)
    | .closure ps b => return .closure (← params ps) (← expr b)
  def block : Surface.Block → E Pipeline.Surface.Block
    | .mk ss t _ => return .mk (← stmts ss) (← expr t)
  def stmts : List Surface.Stmt → E (List Pipeline.Surface.Stmt)
    | [] => return []
    | s :: ss => return (← stmt s) :: (← stmts ss)
  def stmt : Surface.Stmt → E Pipeline.Surface.Stmt
    | .let_ p t v _ => return .let_ (pattern p) (← optTypeExpr t) (← expr v)
    | .require c _ => return .require (← expr c)
    | .requireLet p v _ => return .requireLet (pattern p) (← expr v)
  def argList : List Surface.Arg → E (List Pipeline.Surface.Arg)
    | [] => return []
    | .mk n v :: as => return .mk (n.map ident) (← expr v) :: (← argList as)
  def anyBody : Surface.AnyBody → E Pipeline.Surface.AnyBody
    | .arms es => return .arms (← exprs es)
    | .block b => return .block (← block b)
  def binders : List Surface.Binder → E (List Pipeline.Surface.Binder)
    | [] => return []
    | .mk p d _ :: bs => return .mk (pattern p) (← domain d) :: (← binders bs)
  def domain : Surface.Domain → E Pipeline.Surface.Domain
    | .in_ e => return .in_ (← expr e)
    | .type t => return .type (← typeExpr t)
  def armList : List Surface.Arm → E (List Pipeline.Surface.Arm)
    | [] => return []
    | .mk p b _ :: as => return .mk (pattern p) (← expr b) :: (← armList as)
  -- The compact exporter accepts either spelling for a named, typed closure.
  def closureParams : List Surface.ClosureParam → E (List Pipeline.Surface.Param)
    | [] => return []
    | .mk (.mk (.path ⟨[n], _⟩) _) (some t) _ :: ps =>
      return .mk (ident n) (← typeExpr t) :: (← closureParams ps)
    | _ => throw "Unsupported: inferred or pattern closure parameter"
  def params : List Surface.Param → E (List Pipeline.Surface.Param)
    | [] => return []
    | .mk n t _ :: ps => return .mk (ident n) (← typeExpr t) :: (← params ps)
end

def fieldDecl (f : Surface.FieldDecl) : E Pipeline.Surface.FieldDecl :=
  return { name := ident f.name, ty := ← typeExpr f.ty }

def fnItem (f : Surface.FnItem) : E Pipeline.Surface.FnItem :=
  return { kind := fnKind f.kind, name := ident f.name, selfParam := f.selfParam.isSome,
           params := ← params f.params, ret := ← typeExpr f.ret, body := ← block f.body }

def payload : Surface.Payload → E Pipeline.Surface.Payload
  | .none => return .none
  | .positional ts => return .positional (← typeExprs ts)
  | .named fs => return .named (← fs.mapM fieldDecl)

def typeDef : Surface.TypeDef → E Pipeline.Surface.TypeDef
  | .atoms => return .atoms
  | .variant cs => return .variant (← cs.mapM fun c => return { name := ident c.name, payload := ← payload c.payload })
  | .alias t => return .alias (← typeExpr t)

def modelEntry (e : Surface.ModelEntry) : E Pipeline.Surface.ModelEntry :=
  match e with
  | .atoms t as _ => return .atoms (ident t) (as.map ident)
  | .const n v _ => return .const (ident n) (← expr v)
  | .set k v _ => return .set (ident k) (← expr v)
  | .spec p _ => return .spec (path p)
  | .refines rs _ => return .refines (rs.map fun r => { spec := path r.spec, map := path r.map })
  | .type .. =>
    match e.handler? with
    | some (i, h) => return .handler (ident i) (ident h)
    | none => throw "Unsupported: generic type binding"

def given : Surface.Given → E Pipeline.Surface.Given
  | .type n t _ => return .type (ident n) (← typeExpr t)
  | .const n v _ => return .const (ident n) (← expr v)

def item : Surface.Item → E Pipeline.Surface.Item
  | .use u => do
    let gs ← u.givens.mapM given
    return .use (u.module.dirs.map ident ++ [ident u.module.file]) (u.alias.map ident) gs
  | .const c => return .const (ident c.name) (← typeExpr c.ty) (← optExpr c.value)
  | .type t => return .type (ident t.name) (← typeDef t.def_)
  | .struct s => return .struct (ident s.name) (← s.fields.mapM fieldDecl) (← s.derived.mapM fnItem)
  | .impl i => return .impl (ident i.ty) (← i.items.mapM fnItem)
  | .fn f => return .fn (← fnItem f)
  | .spec s => return .spec (ident s.name) (← s.entries.mapM modelEntry)
  | .model m => return .model (ident m.name) (m.base.map ident) (← m.entries.mapM modelEntry)
  | .test _ => throw "Unsupported: test declaration"
  | .trait _ => throw "Unsupported: trait"
  | .interface i =>
    return .interface (ident i.name) (← i.ops.mapM fun o => return {
      read := o.read || o.spec,
      name := ident o.name, selfParam := o.selfParam.isSome, params := ← params o.params,
      ret := ← typeExpr o.ret })

/-- `elab`'s tree of a file: effect traits lifted, then spans dropped. -/
def file (f : Surface.File) : E Pipeline.Surface.File := do
  let f := (Surface.Pure.read f).toOption.getD f
  let f := (Surface.Effects.lift f).getD f
  return { items := ← f.items.mapM item }

end SurfaceErase
