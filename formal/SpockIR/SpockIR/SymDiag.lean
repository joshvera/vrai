import SpockIR.SymEval

/-!
# Why `evalS` refuses: the first inner error under `symErr`

A loop under a symmetry answers `symErr` whatever its failing element's error (`allS`,
`collectS`), so that the answer does not depend on the names of the permuted atoms. These
functions find the error that was dropped: they re-evaluate the sub-terms of a refused term in
the evaluator's order and report the first error that is not `symErr`, with the path to it.

Diagnostics only: `partial`, and no theorem reads them.
-/

namespace SpockIR

def Err.isSym : Err → Bool
  | .unsupported m => m == symErr.msg
  | _ => false

/-- An inner error, and the path of nodes to it, outermost first. -/
structure Why where
  err : Err
  path : List String

def Why.render (w : Why) : String :=
  s!"{w.err.kind}: {w.err.msg} [at {String.intercalate " > " w.path}]"

/-- The node's kind, for a path. -/
def Expr.kindName : Expr → String
  | .mk (.builtin b _) _ => s!"{repr b}"
  | .mk (.binary op _ _) _ => s!"{repr op}"
  | .mk (.atom ..) _ => "atom"
  | .mk (.const k) _ => s!"const {k}"
  | .mk (.index ..) _ => "index"
  | .mk (.update ..) _ => "update"
  | .mk (.match_ ..) _ => "match"
  | .mk (.set _) _ => "set literal"
  | .mk (.map _) _ => "map literal"
  | .mk (.setOf ..) _ => "setOf"
  | .mk (.seqOf ..) _ => "seqOf"
  | .mk (.sumOf ..) _ => "sumOf"
  | .mk (.mapOf ..) _ => "mapOf"
  | .mk (.choose ..) _ => "choose"
  | .mk (.quant ..) _ => "quant"
  | .mk (.enabled ..) _ => "enabled"
  | .mk (.call f _) _ => s!"call {f}"
  | _ => "node"

private def under (tag : String) : Option Why → Option Why
  | some w => some { w with path := tag :: w.path }
  | none => none

/-- The first answer among lazily tried alternatives. -/
private def firstOf : List (Unit → Option Why) → Option Why
  | [] => none
  | f :: fs => match f () with
    | some w => some w
    | none => firstOf fs

mutual

/-- Why `evalS` fails on `e`: `none` if it answers. -/
partial def whyExpr (c : Ctx) (fuel : Nat) (env : Env) (e : Expr) : Option Why :=
  match evalS budget c fuel env e with
  | .ok _ => none
  | .error err =>
    match whyKids c fuel env e with
    | some w => some w
    | none => some ⟨err, [e.kindName]⟩

partial def whyDomain (c : Ctx) (fuel : Nat) (env : Env) (d : Domain) : Option Why :=
  match domainS budget c fuel env d with
  | .ok _ => none
  | .error err =>
    if !err.isSym then some ⟨err, ["domain"]⟩
    else match d with
      | .set e | .seq e => under "domain" (whyExpr c fuel env e)
      | .type _ => some ⟨err, ["domain"]⟩

/-- Every combination of the binders, then `k` on the environment. -/
partial def whyBinders (c : Ctx) (fuel : Nat) (env : Env) (bs : List (LocalId × Domain))
    (k : Env → Option Why) : Option Why :=
  match bs with
  | [] => k env
  | (l, d) :: rest =>
    match whyDomain c fuel env d with
    | some w => some w
    | none => match domainS budget c fuel env d with
      | .ok dom => firstOf (dom.xs.map fun x _ => whyBinders c fuel (env.put l x) rest k)
      | .error _ => none

partial def whyList (c : Ctx) (fuel : Nat) (env : Env) (es : List Expr) : Option Why :=
  firstOf (es.map fun e _ => whyExpr c fuel env e)

/-- The first failing sub-term of `e`, in the evaluator's order. -/
partial def whyKids (c : Ctx) (fuel : Nat) (env : Env) : Expr → Option Why
  | .mk kind _ =>
  let ev := evalS budget c fuel env
  let asB (e : Expr) : Option Bool := match ev e with
    | .ok (.bool b) => some b
    | _ => none
  let filtered (filter : Option Expr) (v : Expr) (env' : Env) : Option Why :=
    match filter with
    | some f => (whyExpr c fuel env' f).orElse fun _ =>
        if (match evalS budget c fuel env' f with | .ok (.bool true) => true | _ => false)
        then whyExpr c fuel env' v else none
    | none => whyExpr c fuel env' v
  match kind with
  | .field e _ | .component e _ | .unary _ e => whyExpr c fuel env e
  | .binary op a b => under s!"{repr op}" <|
    (whyExpr c fuel env a).orElse fun _ =>
      let run := match op with
        | .and | .implies => asB a == some true
        | .or => asB a == some false
        | _ => true
      if run then whyExpr c fuel env b else none
  | .index a b => under "index" (whyList c fuel env [a, b])
  | .builtin _ args => under "builtin" (whyList c fuel env args)
  | .struct _ args | .ctor _ _ args | .tuple args | .set args | .seq args =>
    whyList c fuel env args
  | .call f args => (whyList c fuel env args).orElse fun _ =>
    match c.prog.fns[f]?, evalsS budget c fuel env args with
    | some fn, .ok vals =>
      let fuel' := if fn.recursive then fuel - 1 else fuel
      under s!"fn {fn.name}" (whyExpr c fuel' (Env.ofArgs vals fn.locals.length) fn.body)
    | _, _ => none
  | .ite cnd t f => (whyExpr c fuel env cnd).orElse fun _ =>
    match asB cnd with
    | some true => whyExpr c fuel env t
    | some false => whyExpr c fuel env f
    | none => none
  | .match_ s arms => (whyExpr c fuel env s).orElse fun _ =>
    match ev s with
    | .ok v => match findArm v env arms with
      | some (env', body) => whyExpr c fuel env' body
      | none => none
    | .error _ => none
  | .let_ l v body => (whyExpr c fuel env v).orElse fun _ =>
    match ev v with
    | .ok x => whyExpr c fuel (env.put l x) body
    | .error _ => none
  | .map es => whyList c fuel env (es.flatMap fun (k, v) => [k, v])
  | .update b ups => under "update" <| whyList c fuel env
      (b :: ups.flatMap fun (path, v) =>
        (path.filterMap fun | .index k => some k | _ => none) ++ [v])
  | .quant _ bs body => under "quant" (whyBinders c fuel env bs fun env' => whyExpr c fuel env' body)
  | .choose l d body => under "choose" (whyBinders c fuel env [(l, d)] fun env' => whyExpr c fuel env' body)
  | .mapOf l d v => under "mapOf" (whyBinders c fuel env [(l, d)] fun env' => whyExpr c fuel env' v)
  | .setOf bs filter v => under "setOf" (whyBinders c fuel env bs (filtered filter v))
  | .seqOf bs filter v => under "seqOf" (whyBinders c fuel env bs (filtered filter v))
  | .sumOf bs v => under "sumOf" (whyBinders c fuel env bs fun env' => whyExpr c fuel env' v)
  | .enabled a args => (whyList c fuel env args).orElse fun _ =>
    match evalsS budget c fuel env args with
    | .ok vals => under "enabled" (whyAction c fuel a vals)
    | .error _ => none
  | _ => none

/-- Why `action(args)` has a failed outcome under a symmetry. -/
partial def whyAction (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) : Option Why :=
  match c.prog.actions[a]? with
  | none => none
  | some act => under s!"action {act.name}" <|
    if !c.actionOk a then some ⟨.unsupported "an atom pattern under a symmetry", []⟩
    else if args.length != act.params || act.params > act.locals.length then
      some ⟨.unsupported s!"action {a} takes {act.params} arguments, given {args.length}", []⟩
    else whyStep c fuel (Env.ofArgs args act.locals.length) act.body

partial def whyStep (c : Ctx) (fuel : Nat) (env : Env) : Step → Option Why
  | .yield e => under "yield" (whyExpr c fuel env e)
  | .stop => none
  | .let_ l v k => (under "let" (whyExpr c fuel env v)).orElse fun _ =>
    match evalS budget c fuel env v with
    | .ok x => whyStep c fuel (env.put l x) k
    | .error _ => none
  | .oneOf l d k => (under "oneOf" (whyDomain c fuel env d)).orElse fun _ =>
    match domainS budget c fuel env d with
    | .ok dom => firstOf (dom.xs.map fun x _ => whyStep c fuel (env.put l x) k)
    | .error _ => none
  | .any bs => firstOf (bs.map fun b _ => whyStep c fuel env b)
  | .ite cnd t f => (under "if" (whyExpr c fuel env cnd)).orElse fun _ =>
    match evalS budget c fuel env cnd with
    | .ok (.bool true) => whyStep c fuel env t
    | .ok (.bool false) => whyStep c fuel env f
    | .ok _ => some ⟨.unsupported "expected a Bool", ["if"]⟩
    | .error _ => none
  | .match_ s arms => (under "match" (whyExpr c fuel env s)).orElse fun _ =>
    match evalS budget c fuel env s with
    | .ok v => match findArm v env arms with
      | some (env', k) => whyStep c fuel env' k
      | none => some ⟨.undefined "no arm of the match matches", ["match"]⟩
    | .error _ => none
  | .bind l a args k => (under "call" (whyList c fuel env args)).orElse fun _ =>
    match evalsS budget c fuel env args with
    | .ok vals => (whyAction c fuel a vals).orElse fun _ =>
      match collectS (outsS budget c fuel a vals) with
      | .ok succs => firstOf (succs.map fun s _ => whyStep c fuel (env.put l s) k)
      | .error _ => none
    | .error _ => none
  | .random l d o => (under "random" (whyDomain c fuel env d)).orElse fun _ =>
    match domainS budget c fuel env d with
    | .ok dom => firstOf (dom.xs.map fun x _ => under "random" (whyExpr c fuel (env.put l x) o))
    | .error _ => none

end

/-- Why `successorsS` refuses the state: the first inner error, with its path. -/
def Ctx.whySuccessorsS (c : Ctx) (s : Val) : Option Why :=
  whyAction c maxDepth c.prog.model.next [s]

def Ctx.whyInitStatesS (c : Ctx) : Option Why := whyAction c maxDepth c.prog.model.init []

/-- Why `predicateS` refuses the state. -/
def Ctx.whyPredicateS (c : Ctx) (f : FnId) (s : Val) : Option Why :=
  match c.prog.fns[f]? with
  | some fn => whyExpr c maxDepth ((Env.new fn.locals.length).put 0 s) fn.body
  | none => none

end SpockIR
