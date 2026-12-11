import Pipeline.Shallow.Gen

/-!
# The proof about the initial states, as Lean source (F0017 M2b, S3c)

Writes the tactic proof of `AllOk (fun s => ∃ x, s = enc x ∧ C x ∧ I x) (init's answer)` that
follows `init`'s action with the lemmas of `Pipeline/Shallow/Init.lean`:

* `letAct x e a`: `e` is evaluated here, and the kernel checks the value (`allOk_letAct`).
* `oneOf x d a`: `d` is evaluated here. If its values are one shape (`Shape`), the body is proved
  once, for the shape's Boolean variables (`allOk_oneOf_shape`). Otherwise there is one case for
  each value (`allOk_oneOf`).
* `ret e`: `e` evaluates (in the kernel) to `enc x` for the state `x` the partial evaluator
  gives, and `x` holds `C` and `I` by `grind`.

A shape is exact: it has as many values as its variables have assignments, so the body proved
for every assignment is proved for the domain and for nothing else that could fail. The cost of
the proof is then the sum of the domains' sizes, not the number of initial states.

Nothing here is trusted: a wrong value or shape makes the kernel reject the proof.
-/

namespace Pipeline.Shallow

open TypedTLA

/-- The values of a choice as one shape: a value over Boolean variables. -/
structure Shape where
  /-- The value, symbolic in the variables. -/
  sv : SV
  /-- The value as Lean source over the variables. -/
  src : String
  /-- Each variable with the Lean source that reads it off a value `v`. -/
  vars : List (String × String)

/-- The common shape of the values `vs`, with variables named `p0`, `p1`, …: where they differ
in a Boolean, a variable; where they differ in a sum's side and not its payload, a variable
tag. `none` where they differ otherwise (integers, keys, payloads). `path` reads the position
off `some v`. -/
partial def shapeOf (p : String) (path : String) (vs : List Val) : StateT Nat Option Shape := do
  let some v0 := vs.head? | failure
  if vs.all (· == v0) then return ⟨SV.ofVal v0, s!"({reprStr v0})", []⟩
  let fresh : StateT Nat Option String := do
    let n ← get; set (n + 1); return s!"{p}{n}"
  let bools := vs.filterMap fun | .bool b => some b | _ => none
  if bools.length == vs.length then
    let a ← fresh
    return ⟨.bool (.bvar a), s!"(.bool {a})", [(a, s!"((({path}).bind Val.bool?).getD false)")]⟩
  let pairs := vs.filterMap fun | .pair a b => some (a, b) | _ => none
  if pairs.length == vs.length then
    let a ← shapeOf p s!"({path}).bind Val.fst?" (pairs.map (·.1))
    let b ← shapeOf p s!"({path}).bind Val.snd?" (pairs.map (·.2))
    return ⟨.pair a.sv b.sv, s!"(.pair {a.src} {b.src})", a.vars ++ b.vars⟩
  let maps := vs.filterMap fun | .map es => some es | _ => none
  if maps.length == vs.length then
    let some es0 := maps.head? | failure
    let keys := es0.map (·.1)
    unless maps.all (fun es => es.map (·.1) == keys) do failure
    let parts ← (List.range keys.length).mapM fun i =>
      shapeOf p s!"({path}).bind (Val.entry? {i})" (maps.map fun es => (es[i]?.map (·.2)).getD v0)
    return ⟨.map (keys.zip (parts.map (·.sv))),
      "(.map [" ++ ", ".intercalate ((keys.zip parts).map fun (k, s) => s!"({reprStr k}, {s.src})") ++ "])",
      (parts.map (·.vars)).flatten⟩
  let sides := vs.filterMap fun | .inl a => some (false, a) | .inr a => some (true, a) | _ => none
  if sides.length == vs.length then
    let some (_, w) := sides.head? | failure
    if sides.all (·.1 == false) then
      let s ← shapeOf p s!"({path}).bind Val.left?" (sides.map (·.2))
      return ⟨.inl s.sv, s!"(.inl {s.src})", s.vars⟩
    if sides.all (·.1 == true) then
      let s ← shapeOf p s!"({path}).bind Val.right?" (sides.map (·.2))
      return ⟨.inr s.sv, s!"(.inr {s.src})", s.vars⟩
    unless sides.all (·.2 == w) do failure
    let t ← fresh
    return ⟨.tag (.bvar t) (SV.ofVal w) (SV.ofVal w),
      s!"(if {t} then .inr ({reprStr w}) else .inl ({reprStr w}))",
      [(t, s!"((({path}).bind Val.tag?).getD false)")]⟩
  failure

/-- The shape of a domain, if it is exact: `2 ^ variables` distinct values. -/
def exactShape (p : String) (vs : List Val) : Option Shape := do
  let (s, _) ← (shapeOf p "some v" vs).run 0
  guard (!s.vars.isEmpty && vs.eraseDups.length == 2 ^ s.vars.length)
  return s

/-- What the proof's writer knows at a point of `init`. -/
structure InitCtx where
  cfg : Cfg
  lay : Lay
  /-- The symbolic environment of the partial evaluator. -/
  sym : Ctx
  /-- The variables bound to concrete values. -/
  vals : List (String × Val) := []
  /-- The definitions `C`, `I` and theirs, which the last step unfolds. -/
  unfoldAll : String
  /-- The proof, at a state `enc lit` with the fields of `lit` as given, of what the predicate
  asks of `lit`; by default `C lit ∧ I lit`. -/
  leaf : Option (List (String × String) → String) := none
  /-- The prefix of the names of the shape definitions. -/
  pre : String := ""

def InitCtx.bind (c : InitCtx) (x : String) (sv : SV) (v : Option Val) : InitCtx :=
  { c with sym := c.sym.bind x sv, vals := match v with | some v => (x, v) :: c.vals | none => c.vals }

/-- The writer's monad: shape definitions written so far, and the number of choices. -/
abbrev IG := StateT (List String × Nat) (Except String)

/-- `e` evaluated at the concrete variables; an error where it reads a variable of a shape. -/
def InitCtx.eval (c : InitCtx) (e : Expr) : Except String Val :=
  let ρ : ValEnv := fun y => c.vals.lookup y
  match evalM c.cfg .empty ρ e with
  | .ok v => pure v
  | .err => throw s!"init: an expression that does not evaluate here: {(repr e).pretty.take 80}"

/-- Indents the first line of a script as a bullet. -/
def bullet (ind script : String) : String :=
  match script.splitOn ind with
  | "" :: rest => String.ofList (ind.toList.drop 2) ++ "· " ++ ind.intercalate rest
  | _ => script

/-- The tactic proof of the action `a` at indentation `ind`. -/
partial def initTac (c : InitCtx) (ind : String) : Action → IG String
  | .letAct x e a => do
    let v ← c.eval e
    let rest ← initTac (c.bind x (SV.ofVal v) (some v)) ind a
    return s!"{ind}refine allOk_letAct (v := {reprStr v}) (by kernel_rfl) ?_\n" ++ rest
  | .oneOf x d a => do
    let .set vs ← c.eval d | throw "init: a choice over a non-set"
    let (defs, k) ← get
    set (defs, k + 1)
    match exactShape s!"c{k}_" vs with
    | some sh =>
      let ns := sh.vars.map (·.1)
      let pat := if ns.length == 1 then ns.headD "" else "(" ++ ", ".intercalate ns ++ ")"
      let ty := " × ".intercalate (ns.map fun _ => "Bool")
      let proj := if ns.length == 1 then (sh.vars.headD ("", "")).2 else
        "(" ++ ", ".intercalate (sh.vars.map (·.2)) ++ ")"
      let defsK := s!"/-- The values of `init`'s choice `{x}`. -/\n" ++
        s!"def {c.pre}shape{k} : {ty} → Val := fun {pat} => {sh.src}\n\n" ++
        s!"/-- Reads a value of `init`'s choice `{x}` off. -/\n" ++
        s!"def {c.pre}proj{k} (v : Val) : {ty} := {proj}\n\n"
      modify fun (ds, n) => (ds ++ [defsK], n)
      let fpat := if ns.length == 1 then ns.headD "" else "⟨" ++ ", ".intercalate ns ++ "⟩"
      let rest ← initTac (c.bind x sh.sv none) ind a
      return s!"{ind}refine allOk_oneOf_shape {c.pre}shape{k} {c.pre}proj{k} (by kernel_rfl) fun {fpat} => ?_\n" ++
        rest
    | none =>
      let rfls := " | ".intercalate (vs.map fun _ => "rfl")
      let cases ← vs.mapM fun v => do
        return bullet (ind ++ "  ") (← initTac (c.bind x (SV.ofVal v) (some v)) (ind ++ "  ") a)
      return s!"{ind}refine allOk_oneOf (xs := {reprStr vs}) (by kernel_rfl) fun v hv => ?_\n" ++
        s!"{ind}simp only [List.mem_cons, List.not_mem_nil, or_false] at hv\n" ++
        s!"{ind}rcases hv with {rfls}\n" ++ String.join cases
  | .req g a => do
    let b ← match c.eval g with
      | .ok (.bool b) => pure b
      | _ => throw "init: a guard that does not evaluate here"
    if b then
      return s!"{ind}refine allOk_req (b := true) (by kernel_rfl) fun _ => ?_\n" ++
        (← initTac c ind a)
    else
      return s!"{ind}exact allOk_req (b := false) (by kernel_rfl) fun h => absurd h (by decide)\n"
  | .ret e => do
    let sv ← match (ev c.sym e).run' {} with
      | .ok sv => pure sv
      | .error m => throw s!"init: {m}"
    let as ← c.lay.assign "x" sv
    let lit := "{ " ++ ", ".intercalate (as.map fun (n, s) => s!"{n} := {s}") ++ " }"
    let leaf := match c.leaf with
      | some f => f as
      | none => s!"by simp only [{c.unfoldAll}]; grind"
    return s!"{ind}exact allOk_ret (s := enc {lit}) (by kernel_rfl)\n" ++
      s!"{ind}  ⟨_, rfl, {leaf}⟩\n"
  | .any _ => throw "init: a disjunction of actions"

/-- The shape definitions and the tactic proof about `init`. -/
def initProof (c : InitCtx) (init : Action) : Except String (String × String) := do
  let (tac, (defs, _)) ← (initTac c "  " init).run ([], 0)
  return (String.join defs, tac)

end Pipeline.Shallow
