import TypedTLA.TypeCheck

/-!
# Typed TLA: computing the checker's hints

`inferAnn` computes the hints (`Ann`) that `infer` and `checkAction` read, by first-order
unification over types with metavariables. It is untrusted: `infer_sound` and
`checkAction_sound` do not depend on it, and a wrong hint only makes the checker refuse.
Metavariables nothing constrains (an empty set never used with an element, say) become
`bool`, at which the checker accepts the term as well as at any other type.

Bound variables and functions are monomorphic, which is all `elab` produces: it inlines
functions and wraps each outside call of a recursive one in its own `letRec`.
-/

namespace TypedTLA
namespace TypeInfer

/-- Types with metavariables. -/
inductive UTy where
  | mvar (n : Nat)
  | bool | int | atom
  | bv (sign : Signedness) (width : IntWidth)
  | pair (a b : UTy)
  | sum (a b : UTy)
  | set (e : UTy)
  | map (k v : UTy)
  | seq (e : UTy)
  deriving Inhabited, Repr, BEq

def UTy.ofTy : Ty → UTy
  | .bool => .bool
  | .int | .range _ _ => .int
  | .atom => .atom
  | .bv s w => .bv s w
  | .pair a b => .pair (ofTy a) (ofTy b)
  | .sum a b => .sum (ofTy a) (ofTy b)
  | .set e => .set (ofTy e)
  | .map k v => .map (ofTy k) (ofTy v)
  | .seq e => .seq (ofTy e)

/-- Hints with metavariables, in the shape of `Ann`. -/
inductive UAnn where
  | mk (t : UTy) (kids : List UAnn)
  deriving Inhabited

structure St where
  subst : Array (Option UTy) := #[]

abbrev M := StateT St (Except String)

def fresh : M UTy := do
  let s ← get
  set { s with subst := s.subst.push none }
  return .mvar s.subst.size

/-- Follow solved metavariables at the head. -/
partial def walk (t : UTy) : M UTy := do
  match t with
  | .mvar n =>
      match (← get).subst[n]? with
      | some (some u) => walk u
      | _ => return t
  | _ => return t

partial def occurs (n : Nat) (t : UTy) : M Bool := do
  match ← walk t with
  | .mvar m => return n == m
  | .pair a b | .sum a b | .map a b => return (← occurs n a) || (← occurs n b)
  | .set e | .seq e => occurs n e
  | _ => return false

partial def unify (a b : UTy) : M Unit := do
  let a ← walk a
  let b ← walk b
  match a, b with
  | .mvar n, .mvar m => if n == m then return () else bindVar n b
  | .mvar n, _ => bindVar n b
  | _, .mvar m => bindVar m a
  | .bool, .bool | .int, .int | .atom, .atom => return ()
  | .bv s w, .bv s' w' =>
      if s == s' && w == w' then return () else throw "bit-vector types differ"
  | .pair a₁ b₁, .pair a₂ b₂ | .sum a₁ b₁, .sum a₂ b₂ | .map a₁ b₁, .map a₂ b₂ =>
      do unify a₁ a₂; unify b₁ b₂
  | .set e₁, .set e₂ | .seq e₁, .seq e₂ => unify e₁ e₂
  | _, _ => throw s!"cannot unify {repr a} with {repr b}"
where
  bindVar (n : Nat) (t : UTy) : M Unit := do
    if ← occurs n t then throw "infinite type"
    modify fun s => { s with subst := s.subst.set! n (some t) }

/-- The type with every solved metavariable replaced, and the rest as `bool`. -/
partial def zonk (t : UTy) : M Ty := do
  match ← walk t with
  | .mvar _ | .bool => return .bool
  | .int => return .int
  | .atom => return .atom
  | .bv s w => return .bv s w
  | .pair a b => return .pair (← zonk a) (← zonk b)
  | .sum a b => return .sum (← zonk a) (← zonk b)
  | .set e => return .set (← zonk e)
  | .map k v => return .map (← zonk k) (← zonk v)
  | .seq e => return .seq (← zonk e)

partial def zonkAnn : UAnn → M Ann
  | .mk t kids => do return .mk (← zonk t) (← kids.mapM zonkAnn)

abbrev Env := List (Var × UTy)
abbrev FEnv := List (Var × (UTy × UTy))

def look (env : Env) (x : Var) : M UTy :=
  match env.lookup x with
  | some t => return t
  | none => throw s!"unbound variable {x}"

def leaf (t : UTy) : UAnn := .mk t []
def node (t : UTy) (kids : List UAnn) : UAnn := .mk t kids

/-- The constructor of an expression, with its binder, for error messages. -/
def head : Expr → String
  | .var x => s!"var {x}"
  | .letIn x .. => s!"letIn {x}"
  | .letRec f .. => s!"letRec {f}"
  | .call f .. => s!"call {f}"
  | .forallIn x .. | .existsIn x .. | .comp x .. | .mapOf x .. | .choose x .. => s!"binder {x}"
  | .matchSum _ x _ y _ => s!"matchSum {x} {y}"
  | e => ((toString (repr e)).takeWhile (· != ' ')).toString

mutual
/-- The type of an expression and its hints. An error names the constructors from the failing
node outwards (the first few). -/
partial def expr (φ : FEnv) (env : Env) (e : Expr) : M (UTy × UAnn) :=
  tryCatch (exprAt φ env e) fun err =>
    throw (if err.length < 400 then err ++ " < " ++ head e else err)

partial def exprAt (φ : FEnv) (env : Env) : Expr → M (UTy × UAnn)
  | .var x => do let t ← look env x; return (t, leaf t)
  | .boolLit _ => return (.bool, leaf .bool)
  | .intLit _ => return (.int, leaf .int)
  | .bvLit s w _ => return (.bv s w, leaf (.bv s w))
  | .atomLit _ => return (.atom, leaf .atom)
  | .not e => un .bool .bool e
  | .and a b | .or a b | .imp a b => bin .bool .bool a b
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => bin .int .int a b
  | .lt a b | .le a b => bin .int .bool a b
  | .bvArith _ _ a b | .bvDivRem _ a b | .bvBitwise _ a b => do
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      unify ta tb
      return (ta, node ta [na, nb])
  | .bvNot e => do let (t, n) ← expr φ env e; return (t, node t [n])
  | .bvCast s w e => do let (_, n) ← expr φ env e; return (.bv s w, node (.bv s w) [n])
  | .bvToInt e => do let (_, n) ← expr φ env e; return (.int, node .int [n])
  | .bvCmp _ a b => do
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      unify ta tb
      return (.bool, node .bool [na, nb])
  | .ite c t e => do
      let (tc, nc) ← expr φ env c
      unify tc .bool
      let (tt, nt) ← expr φ env t
      let (te, ne) ← expr φ env e
      unify tt te
      return (tt, node tt [nc, nt, ne])
  | .eq a b => do
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      unify ta tb
      return (.bool, node .bool [na, nb])
  | .letIn x e b => do
      let (te, ne) ← expr φ env e
      let (tb, nb) ← expr φ ((x, te) :: env) b
      return (tb, node tb [ne, nb])
  | .pair a b => do
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      return (.pair ta tb, node (.pair ta tb) [na, nb])
  | .fst e => do
      let a ← fresh; let b ← fresh
      let (t, n) ← expr φ env e
      unify t (.pair a b)
      return (a, node a [n])
  | .snd e => do
      let a ← fresh; let b ← fresh
      let (t, n) ← expr φ env e
      unify t (.pair a b)
      return (b, node b [n])
  | .inl e => do
      let b ← fresh
      let (t, n) ← expr φ env e
      return (.sum t b, node (.sum t b) [n])
  | .inr e => do
      let a ← fresh
      let (t, n) ← expr φ env e
      return (.sum a t, node (.sum a t) [n])
  | .matchSum s x eL y eR => do
      let a ← fresh; let b ← fresh
      let (ts, ns) ← expr φ env s
      unify ts (.sum a b)
      let (tl, nl) ← expr φ ((x, a) :: env) eL
      let (tr, nr) ← expr φ ((y, b) :: env) eR
      unify tl tr
      return (tl, node tl [ns, nl, nr])
  | .setEmpty => do let a ← fresh; return (.set a, leaf (.set a))
  | .setInsert e es => do
      let (te, ne) ← expr φ env e
      let (ts, ns) ← expr φ env es
      unify ts (.set te)
      return (.set te, node (.set te) [ne, ns])
  | .rangeSet lo hi => do
      let (_, n) ← bin .int .int lo hi
      return (.set .int, match n with | .mk _ k => node (.set .int) k)
  | .mem a b => do
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      unify tb (.set ta)
      return (.bool, node .bool [na, nb])
  | .setUnion a b | .setInter a b | .setDiff a b => do
      let el ← fresh
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      unify ta (.set el); unify tb (.set el)
      return (.set el, node (.set el) [na, nb])
  | .setCard e => do
      let el ← fresh
      let (t, n) ← expr φ env e
      unify t (.set el)
      return (.int, node .int [n])
  | .bigUnion e => do
      let el ← fresh
      let (t, n) ← expr φ env e
      unify t (.set (.set el))
      return (.set el, node (.set el) [n])
  | .powerset e => do
      let el ← fresh
      let (t, n) ← expr φ env e
      unify t (.set el)
      return (.set (.set el), node (.set (.set el)) [n])
  | .setMaps d r => do
      let k ← fresh; let v ← fresh
      let (td, nd) ← expr φ env d
      let (tr, nr) ← expr φ env r
      unify td (.set k); unify tr (.set v)
      return (.set (.map k v), node (.set (.map k v)) [nd, nr])
  | .mapEmpty => do let k ← fresh; let v ← fresh; return (.map k v, leaf (.map k v))
  | .mapIdx m k => do
      let tk ← fresh; let tv ← fresh
      let (tm, nm) ← expr φ env m
      unify tm (.map tk tv)
      let (tk', nk) ← expr φ env k
      unify tk' tk
      return (tv, node tv [nm, nk])
  | .mapUpdate m k v => do
      let tk ← fresh; let tv ← fresh
      let (tm, nm) ← expr φ env m
      unify tm (.map tk tv)
      let (tk', nk) ← expr φ env k
      unify tk' tk
      let (tv', nv) ← expr φ env v
      unify tv' tv
      return (.map tk tv, node (.map tk tv) [nm, nk, nv])
  | .mapDom m => do
      let tk ← fresh; let tv ← fresh
      let (tm, nm) ← expr φ env m
      unify tm (.map tk tv)
      return (.set tk, node (.set tk) [nm])
  | .seqEmpty => do let a ← fresh; return (.seq a, leaf (.seq a))
  | .seqSingle e => do let (t, n) ← expr φ env e; return (.seq t, node (.seq t) [n])
  | .head e => do
      let el ← fresh
      let (t, n) ← expr φ env e
      unify t (.seq el)
      return (el, node el [n])
  | .tail e => do
      let el ← fresh
      let (t, n) ← expr φ env e
      unify t (.seq el)
      return (.seq el, node (.seq el) [n])
  | .seqAppend a b => do
      let el ← fresh
      let (ta, na) ← expr φ env a
      let (tb, nb) ← expr φ env b
      unify ta (.seq el); unify tb (.seq el)
      return (.seq el, node (.seq el) [na, nb])
  | .seqLen e => do
      let el ← fresh
      let (t, n) ← expr φ env e
      unify t (.seq el)
      return (.int, node .int [n])
  | .seqIdx s i => do
      let el ← fresh
      let (ts, ns) ← expr φ env s
      unify ts (.seq el)
      let (ti, ni) ← expr φ env i
      unify ti .int
      return (el, node el [ns, ni])
  | .seqSlice s lo hi => do
      let el ← fresh
      let (ts, ns) ← expr φ env s
      unify ts (.seq el)
      let (tl, nl) ← expr φ env lo
      let (th, nh) ← expr φ env hi
      unify tl .int; unify th .int
      return (.seq el, node (.seq el) [ns, nl, nh])
  | .forallIn x dom body | .existsIn x dom body => do
      let (td, nd, el) ← domain dom
      let _ := td
      let (tb, nb) ← expr φ ((x, el) :: env) body
      unify tb .bool
      return (.bool, node .bool [nd, nb])
  | .comp x dom pred body => do
      let (_, nd, el) ← domain dom
      let (tp, np) ← expr φ ((x, el) :: env) pred
      unify tp .bool
      let (tb, nb) ← expr φ ((x, el) :: env) body
      return (.set tb, node (.set tb) [nd, np, nb])
  | .mapOf x dom body => do
      let (_, nd, el) ← domain dom
      let (tb, nb) ← expr φ ((x, el) :: env) body
      return (.map el tb, node (.map el tb) [nd, nb])
  | .choose x dom pred => do
      let (_, nd, el) ← domain dom
      let (tp, np) ← expr φ ((x, el) :: env) pred
      unify tp .bool
      return (el, node el [nd, np])
  | .call f arg => do
      match φ.lookup f with
      | some (ta, tr) =>
          let (t, n) ← expr φ env arg
          unify t ta
          return (tr, node tr [n])
      | none => throw s!"unbound function {f}"
  | .letRec f x body e => do
      let ta ← fresh; let tr ← fresh
      let φ' := (f, (ta, tr)) :: φ
      let (tb, nb) ← expr φ' ((x, ta) :: env) body
      unify tb tr
      let (te, ne) ← expr φ' env e
      return (te, node (.pair ta tr) [nb, ne])
where
  un (arg res : UTy) (e : Expr) : M (UTy × UAnn) := do
    let (t, n) ← expr φ env e
    unify t arg
    return (res, node res [n])
  bin (arg res : UTy) (a b : Expr) : M (UTy × UAnn) := do
    let (ta, na) ← expr φ env a
    let (tb, nb) ← expr φ env b
    unify ta arg; unify tb arg
    return (res, node res [na, nb])
  domain (dom : Expr) : M (UTy × UAnn × UTy) := do
    let el ← fresh
    let (td, nd) ← expr φ env dom
    unify td (.set el)
    return (td, nd, el)

end

/-- The hints of an action whose successors have type `res`. -/
partial def action (env : Env) (res : UTy) : Action → M UAnn
  | .ret e => do
      let (t, n) ← expr [] env e
      unify t res
      return node res [n]
  | .letAct x e a => do
      let (t, n) ← expr [] env e
      let na ← action ((x, t) :: env) res a
      return node res [n, na]
  | .req c a => do
      let (t, n) ← expr [] env c
      unify t .bool
      let na ← action env res a
      return node res [n, na]
  | .any [] => return leaf res
  | .any (b :: bs) => do
      let nb ← action env res b
      let nr ← action env res (.any bs)
      return node res [nb, nr]
  | .oneOf x dom a => do
      let el ← fresh
      let (t, n) ← expr [] env dom
      unify t (.set el)
      let na ← action ((x, el) :: env) res a
      return node res [n, na]

end TypeInfer
end TypedTLA
