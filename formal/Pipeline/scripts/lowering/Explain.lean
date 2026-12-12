import Pipeline.Lowering.Check
open Pipeline Pipeline.Lowering SpockIR

partial def patLocals : Pattern → List LocalId
  | .bind l => [l]
  | .ctor _ _ ps | .tuple ps | .or ps => ps.flatMap patLocals
  | _ => []

def domE : Domain → List Expr
  | .set e | .seq e => [e]
  | .type _ => []

/-- Children with the locals each node binds. -/
partial def kids : Expr → List Expr × List LocalId
  | .mk k _ => match k with
    | .field a _ | .component a _ | .unary _ a => ([a], [])
    | .index a b | .binary _ a b => ([a, b], [])
    | .builtin _ as | .call _ as | .struct _ as | .ctor _ _ as | .tuple as | .set as | .seq as
    | .enabled _ as => (as, [])
    | .ite a b c => ([a, b, c], [])
    | .match_ s arms => (s :: arms.map (·.2), arms.flatMap (patLocals ·.1))
    | .let_ l a b => ([a, b], [l])
    | .map es => (es.flatMap fun (a, b) => [a, b], [])
    | .update b ups => (b :: ups.flatMap (fun (p, v) =>
        v :: p.filterMap (fun | .index k => some k | _ => none)), [])
    | .quant _ bs body | .sumOf bs body => (bs.flatMap (domE ·.2) ++ [body], bs.map (·.1))
    | .setOf bs f v | .seqOf bs f v => (bs.flatMap (domE ·.2) ++ f.toList ++ [v], bs.map (·.1))
    | .choose l d b | .mapOf l d b => (domE d ++ [b], [l])
    | _ => ([], [])

partial def allBound (e : Expr) : List LocalId :=
  let (ks, bs) := kids e; bs ++ ks.flatMap allBound

def label (e : Expr) : String := match e with
  | .mk (.builtin b _) _ => s!"builtin {(repr b).pretty}"
  | .mk (.binary op _ _) _ => s!"binary {(repr op).pretty}"
  | .mk (.unary op _) _ => s!"unary {(repr op).pretty}"
  | .mk (.match_ _ arms) _ => s!"match expr ({arms.length} arms)"
  | .mk (.quant _ bs _) _ => s!"quant {bs.length}"
  | .mk (.setOf bs _ _) _ => s!"setOf {bs.length}"
  | .mk k _ => ((repr k).pretty.splitOn " ").head!

partial def minimal (C : Cx) (N : Nat) (sc : Scope) (e : Expr) : List String :=
  let bound := allBound e
  let sc' := sc.filter fun (l, _, _) => !bound.contains l
  if (liftP C liftFuel 0 N sc' e).isSome then [] else
  let below := (kids e).1.flatMap (minimal C N sc)
  if below.isEmpty then [label e] else below

partial def stepEs : Step → List Expr
  | .yield e => [e]
  | .stop => []
  | .let_ _ v k => v :: stepEs k
  | .oneOf _ d k => domE d ++ stepEs k
  | .any bs => bs.flatMap stepEs
  | .ite c t e => c :: stepEs t ++ stepEs e
  | .match_ s arms => s :: arms.flatMap (stepEs ·.2)
  | .bind _ _ as k => as ++ stepEs k
  | .random _ d o => domE d ++ [o]

def scopeOf (ls : List Local) : Scope :=
  ls.zipIdx.map fun (l, i) => (i, localVar 0 i, l.ty)

def main (args : List String) : IO Unit := do
  for ir in args do
    let P ← match Lean.Json.parse (← IO.FS.readFile ir) >>= SpockIR.decodeProgram with
      | .ok p => pure p | .error e => throw (IO.userError e)
    let some c := (SpockIR.Ctx.load P).toOption | IO.println s!"{ir}\tload"
    let some C := mkCx c | IO.println s!"{ir}\tcx"
    if (liftModel C liftFuel).isSome then continue
    let mut out : List String := []
    for a in P.actions do
      let sc := scopeOf a.locals
      for e in stepEs a.body do out := out ++ minimal C a.locals.length sc e
    for f in P.fns do
      let sc := scopeOf f.locals
      out := out ++ minimal C f.locals.length sc f.body
    IO.println s!"{ir}\t{(out.map (·.replace "\n" "")).eraseDups}\t{refusedPart C}"
