import Surface.Syntax

/-! Span-free range endpoint identity (F0019). Use the constructor and
all its operands, never a diagnostic rendering, a span or a hash. -/

namespace Surface.Check.BoundSyntax

/-- Length framing keeps arbitrary identifiers and string literals distinct
from delimiters. Tags are fixed by the grammar. -/
def node (tag : String) (args : List String) : String :=
  tag ++ "[" ++ String.join (args.map fun s => toString s.utf8ByteSize ++ ":" ++ s) ++ "]"

structure Scope where
  path : Path → String
  typePath : Path → String

private abbrev Code := Option String
private def pack (tag : String) (args : List Code) : Code :=
  (args.mapM id).map (node tag)
private def many {α} (f : α → Code) (xs : List α) : Code := pack "list" (xs.map f)
private def opt {α} (f : α → Code) : Option α → Code
  | none => some "absent"
  | some x => pack "some" [f x]
private def name (x : Ident) : Code := some x.text
private def field {α} (f : α → Code) (x : Ident × Option α) : Code :=
  pack "field" [name x.1, opt f x.2]

def pat (s : Scope) : Nat → Pattern → Code
  | 0, _ => none
  | n+1, .mk k _ =>
    let p := pat s n
    match k with
    | .wild => some "wild"
    | .path x => some (node "path" [s.path x])
    | .int i => some (node "int" [toString i])
    | .bitVec b => some (node "bits" [b])
    | .bool b => some (node "bool" [toString b])
    | .positional x ps => pack "pos" [some (s.path x), many p ps]
    | .named x fs rest => pack "named" [some (s.path x), many (field p) fs, some (toString rest)]
    | .tuple ps => pack "tuple" [many p ps]
    | .or ps => pack "or" [many p ps]

mutual
def ty (s : Scope) : Nat → TypeExpr → Code
  | 0, _ => none
  | n+1, .mk k _ =>
    let t := ty s n
    match k with
    | .path p args =>
      pack "type" [some (if args.isEmpty then s.typePath p else s.path p), many t args]
    | .anyTrait p args => pack "trait" [some (s.path p), many t args]
    | .fnType ps r => pack "fn" [many t ps, t r]
    | .tuple ts => pack "tuple" [many t ts]
    | .range l h inc => pack "range" [expr s n l, expr s n h, some (toString inc)]

def block (s : Scope) : Nat → Block → Code
  | 0, _ => none
  | n+1, .mk ss tail _ =>
    let e := expr s n
    let p := pat s n
    let stmt : Stmt → Code := fun
      | .let_ x t v _ => pack "let" [p x, opt (ty s n) t, e v]
      | .require c _ => pack "require" [e c]
      | .requireLet x v _ => pack "requireLet" [p x, e v]
    pack "block" [many stmt ss, e tail]

def expr (s : Scope) : Nat → Expr → Code
  | 0, _ => none
  | n+1, .mk k _ =>
    let e := expr s n
    let b := block s n
    let t := ty s n
    let arg : Arg → Code := fun | .mk a v => pack "arg" [opt name a,e v]
    let arm : Arm → Code := fun | .mk p v _ => pack "arm" [pat s n p,e v]
    let binder : Binder → Code := fun
      | .mk p (.type x) _ => pack "type" [pat s n p,t x]
      | .mk p (.in_ v) _ => pack "in" [pat s n p,e v]
    match k with
    | .bool x => some (node "bool" [toString x])
    | .int x => some (node "int" [toString x])
    | .floatLit x => some (node "float" [x])
    | .charLit x => some (node "char" [String.singleton x])
    | .strLit x => some (node "str" [x])
    | .bitVec x => some (node "bits" [x])
    | .path p => some (node "path" [s.path p])
    | .genericPath p ts m => pack "generic" [some (s.path p),many t ts,opt name m]
    | .selfValue => some "self"
    | .hole => some "hole"
    | .tuple xs => pack "tuple" [many e xs]
    | .set xs => pack "set" [many e xs]
    | .setOf v bs f => pack "setOf" [e v,many binder bs,opt e f]
    | .map xs => pack "map" [many (fun (k,v) => pack "entry" [e k,e v]) xs]
    | .mapOf k v bs => pack "mapOf" [e k,e v,many binder bs]
    | .seq xs => pack "seq" [many e xs]
    | .seqOf v bs f => pack "seqOf" [e v,many binder bs,opt e f]
    | .struct p ts fs base => pack "struct" [some (s.path p),many t ts,many (field e) fs,opt e base]
    | .call c args => pack "call" [e c,many arg args]
    | .method r m args => pack "method" [e r,name m,many arg args]
    | .field v f => pack "field" [e v,name f]
    | .component v i _ => pack "component" [e v,some (toString i)]
    | .index v i => pack "index" [e v,e i]
    | .unary op v => pack "unary" [some (toString op.ctorIdx),e v]
    | .binary op l r => pack "binary" [some (toString op.ctorIdx),e l,e r]
    | .range l h i => pack "range" [e l,e h,some (toString i)]
    | .if_ c a o => pack "if" [e c,b a,opt e o]
    | .match_ v as_ => pack "match" [e v,many arm as_]
    | .guardedMatch v as_ =>
      pack "guarded" [e v,many (fun (a,g) => pack "when" [arm a,opt e g]) as_]
    | .try_ v => pack "try" [e v]
    | .block x => b x
    | .within c x => pack "within" [some (toString c),b x]
    | .quant q bs x => pack "quant" [some (toString q.ctorIdx),many binder bs,b x]
    | .any bs (.arms xs) => pack "arms" [many binder bs,many e xs]
    | .any bs (.block x) => pack "anyBlock" [many binder bs,b x]
    | .random i v x => pack "random" [name i,e v,b x]
    | .closure ps v =>
      pack "closure" [many (fun | .mk i x _ => pack "param" [name i,t x]) ps,e v]
    | .lambda style ps r v =>
      let param : ClosureParam → Code := fun | .mk p x _ => pack "param" [pat s n p,opt t x]
      pack "lambda" [some (toString style.ctorIdx),many param ps,opt t r,e v]
end

end Surface.Check.BoundSyntax
