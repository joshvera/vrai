import Pipeline.Lowering.Check
import Pipeline.Surface.Tr.Reading

open Lean TypedTLA Pipeline.Lowering

set_option maxRecDepth 8192
set_option maxHeartbeats 0

structure Fixture where
  id : String
  left : Action
  right : Action
  control : Action
  candidates : List Val
  controlCandidates : List Val

def singleton (e : TypedTLA.Expr) : TypedTLA.Expr := .setInsert e .setEmpty

/-- Project one returned field, preserving the map binder for keyed initializers. -/
def constructorAlias (id : String) (keyed : Bool) (value changed : TypedTLA.Expr) (v w : Val) : Fixture :=
  let finish (x : Var) : Action :=
    .ret (if keyed then .mapOf "k" (singleton (.intLit 0)) (.var x)
      else .pair (.var x) (.boolLit false))
  let result (value : Val) : Val :=
    if keyed then .map [(.int 0, value)] else .pair value (.bool false)
  ⟨id, .letAct "ctor" value (finish "ctor"),
    .letAct "ctor" value (.letAct "h" (.var "ctor") (finish "h")),
    .letAct "ctor" changed (.letAct "h" (.var "ctor") (finish "h")),
    [result v], [result w]⟩

/-- Project the `write` call out of the choice over keys, keeping its parameter alias. -/
def keyedWrite (id : String) : Fixture :=
  let chooseKey := Action.oneOf "key" (.setInsert (.intLit 0) .setEmpty)
  let write (x : Var) : Action := .ret (.add (.var x) (.intLit 1))
  ⟨id, chooseKey (write "key"),
    chooseKey (.letAct "write.k" (.var "key") (write "write.k")),
    chooseKey (.letAct "write.k" (.var "key") (.ret (.add (.var "write.k") (.intLit 2)))),
    [.int 1], [.int 2]⟩

def fixtureSet : List Fixture :=
  let cell (id : String) (keyed : Bool := false) :=
    constructorAlias id keyed (.intLit 0) (.intLit 1) (.int 0) (.int 1)
  let requireState (x : Var) (tag : Int) :=
    Action.req (.forallIn "p" (singleton (.intLit tag)) (.eq (.var x) (.var "p")))
      (.ret (.var x))
  let byz := Fixture.mk "bcast_byz/no_bcast:init"
    (.letAct "computed" (.intLit 0) (requireState "computed" 0))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 0)))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 1)))
    [.int 0] []
  let chooseProcess := Action.oneOf "p" (singleton (.intLit 0))
  let received (x : Var) (tag : Int) :=
    Action.oneOf "msgs" (singleton (singleton (.intLit 0)))
      (.req (.letIn "s" (.var "msgs") (.forallIn "member" (singleton (.var x))
        (.mem (.var "member") (.var "s")))) (.ret (.pair (.var x) (.intLit tag))))
  let folklore := Fixture.mk "bcast_folklore/four:next"
    (chooseProcess (received "p" 0))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p" 0)))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p" 1)))
    [.pair (.int 0) (.int 0)] [.pair (.int 0) (.int 1)]
  [cell "init_order/m:init",
   constructorAlias "keyed_log/mem:init" true
     .seqEmpty (.seqSingle (.intLit 1)) (.seq []) (.seq [.int 1]),
   keyedWrite "keyed_log/mem:next",
   cell "keyed_log/tail:init" true,
   keyedWrite "keyed_log/tail:next",
   cell "two_counters/m:init",
   byz, folklore]

def renamed (a : Action) : Action := ((Spike.renA [] a).run 0).1

-- Fresh data binders share this prefix. The probe checks it against the free
-- data names of the input. Recursive function names have a separate scope.
def probePrefix : String := "loweringSix."

partial def probeExpr (env : Spike.Ren) (depth : Nat) (e : TypedTLA.Expr) : TypedTLA.Expr :=
  let x := s!"{probePrefix}{depth}"
  let sub := probeExpr env depth
  let bound := fun y => probeExpr ((y, .var x) :: env) (depth + 1)
  match e with
  | .var y => Spike.look env y
  | .letIn y d b => .letIn x (sub d) (bound y b)
  | .forallIn y d b => .forallIn x (sub d) (bound y b)
  | .existsIn y d b => .existsIn x (sub d) (bound y b)
  | .comp y d p b => .comp x (sub d) (bound y p) (bound y b)
  | .mapOf y d b => .mapOf x (sub d) (bound y b)
  | .choose y d b => .choose x (sub d) (bound y b)
  | .matchSum d y a z b => .matchSum (sub d) x (bound y a) x (bound z b)
  | .letRec f y b a => .letRec f x (bound y b) (sub a)
  | .bvArith mode op a b => .bvArith mode op (sub a) (sub b)
  | .bvDivRem isRem a b => .bvDivRem isRem (sub a) (sub b)
  | .bvBitwise op a b => .bvBitwise op (sub a) (sub b)
  | .bvNot a => .bvNot (sub a)
  | .bvCmp strict a b => .bvCmp strict (sub a) (sub b)
  | .bvCast sign width a => .bvCast sign width (sub a)
  | .bvToInt a => .bvToInt (sub a)
  | _ => Spike.mapSub sub e

partial def probeAction (eraseAliases : Bool) (defined : List Var)
    (env : Spike.Ren) (depth : Nat) (a : Action) : Action :=
  let x := s!"{probePrefix}{depth}"
  let sub := probeExpr env depth
  let next := probeAction eraseAliases defined env depth
  let bound := fun y => probeAction eraseAliases defined ((y, .var x) :: env) (depth + 1)
  match a with
  | .ret e => .ret (sub e)
  | .letAct y e body =>
    let keep : Unit → Action := fun _ => .letAct x (sub e) (bound y body)
    match e with
    | .var z =>
      if eraseAliases && ((env.lookup z).isSome || defined.contains z) then
        probeAction eraseAliases defined ((y, sub e) :: env) depth body
      else keep ()
    | _ => keep ()
  | .req e body => .req (sub e) (next body)
  | .any bs => .any (bs.map next)
  | .oneOf y d body => .oneOf x (sub d) (bound y body)

def probe (eraseAliases : Bool) (defined : List Var) (a : Action) : IO Action := do
  if (Pipeline.freeA a).any (·.startsWith probePrefix) then
    throw (IO.userError "probe binder prefix collides with a free variable")
  return probeAction eraseAliases defined [] 0 a

/-- Typed count of the subset predicates that carry the folklore expression alias. -/
partial def subsetAliasGuards : Action → Nat
  | .req (.letIn _ (.var _) (.forallIn _ _ (.mem _ _))) a => 1 + subsetAliasGuards a
  | .req _ a | .oneOf _ _ a | .letAct _ _ a => subsetAliasGuards a
  | .any bs => (bs.map subsetAliasGuards).sum
  | .ret _ => 0

def alphaEq := Pipeline.Surface.Tr.alphaEqA Pipeline.Surface.Tr.alphaFuel [] []

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

def runFixtures (seed : Bool := false) : IO Unit := do
  let c := Pipeline.Surface.elabCfg
  let env : ValEnv := fun _ => none
  for f in fixtureSet do
    let right := if seed then f.control else f.right
    let control := if seed then f.left else f.control
    let eval := evalActionM c env
    let proved := aeqA c [] []
    let alpha ← probe false [] right
    let actionOnly ← probe true [] right
    emit [("id", toJson f.id), ("spike", toJson (Spike.partA f.id f.left right).ok),
      ("proved", toJson (proved f.left right)),
      ("rightRenamed", toJson (proved f.left (renamed right))),
      ("rightAlphaEquivalent", toJson (alphaEq right alpha)),
      ("rightAlphaOnly", toJson (proved f.left alpha)),
      ("rightActionAliasesOnly", toJson (proved f.left actionOnly)),
      ("subsetAliasGuards", toJson (subsetAliasGuards right)),
      ("probedSubsetAliasGuards", toJson (subsetAliasGuards actionOnly)),
      ("controlSpike", toJson (Spike.partA f.id f.left control).ok),
      ("controlProved", toJson (proved f.left control)),
      ("witness", toJson (decide (eval f.left = (f.candidates, false) ∧
        eval right = (f.candidates, false) ∧ eval control = (f.controlCandidates, false) ∧
        f.candidates ≠ f.controlCandidates)))]
  -- The exploratory pass erases an unused alias to an undefined variable.
  let a := Action.ret (.intLit 0)
  let b := Action.letAct "unused" (if seed then .intLit 1 else .var "missing") a
  let actionOnly ← probe true [] b
  emit [("id", "undefined_alias"), ("spike", toJson (Spike.partA "undefined_alias" a b).ok),
    ("proved", toJson (aeqA c [] [] a b)),
    ("rightActionAliasesOnly", toJson (aeqA c [] [] a actionOnly)),
    ("rightAlphaEquivalent", toJson (alphaEq b actionOnly)),
    ("witness", toJson (decide (evalActionM c env a = ([.int 0], false) ∧
      evalActionM c env b = ([], true))))]

/-- Extract the actual comparison inputs. This repeats the spike's lift entry points from
`Spike.compareModel`, so its action can be inspected alongside the proved lift's. -/
def extract (graphs spec model ir : String) (parts : List String) (seed : String := "") : IO Unit := do
  let g ← Pipeline.Surface.Tr.graphOf graphs spec
  let j ← IO.FS.readFile ir
  let p ← IO.ofExcept (Json.parse j >>= SpockIR.decodeProgram)
  let ctx ← IO.ofExcept ((SpockIR.Ctx.load p).mapError (·.msg))
  let r ← IO.ofExcept ((Pipeline.Surface.Tr.Frontend.tr g).meaning model)
  let some cx := mkCx ctx | throw (IO.userError "mkCx refused")
  let some lifted := liftModel cx liftFuel | throw (IO.userError (refusedPart cx))
  let sc : Spike.LCx := { prog := p, ctx }
  let spikeInit ← IO.ofExcept ((Spike.liftCall sc #[] p.model.init [] .ret).run' 0)
  let spikeNext ← IO.ofExcept ((do
    let some act := p.actions[p.model.next]? | Spike.fail "no next"
    let σ := Spike.Frame.put (Array.replicate act.locals.length none) 0 (.var "self")
    Spike.liftS sc σ .ret act.body).run' 0)
  for (part, names, a, b, s) in [
      ("init", [], lifted.init, r.model.init, spikeInit),
      ("next", stateVars, lifted.next, r.model.next, spikeNext)] do
    if parts.contains part then
      let eq := aeqA lifted.cfg names []
      let alpha ← probe false names b
      let actionOnly ← match seed with
        | "probe-alpha-only" => pure alpha
        | "probe-drop-expression" => pure (renamed b)
        | _ => probe true names b
      emit [("part", toJson part), ("proved", toJson (eq a b)),
        ("spike", toJson (Spike.partA part s b).ok),
        ("spikeOnProvedPair", toJson (Spike.partA part a b).ok),
        ("leftRenamed", toJson (eq (renamed a) b)),
        ("rightRenamed", toJson (eq a (renamed b))),
        ("bothRenamed", toJson (eq (renamed a) (renamed b))),
        ("rightAlphaEquivalent", toJson (alphaEq b alpha)),
        ("rightAlphaOnly", toJson (eq a alpha)),
        ("rightActionAliasesOnly", toJson (eq a actionOnly)),
        ("subsetAliasGuards", toJson (subsetAliasGuards b)),
        ("probedSubsetAliasGuards", toJson (subsetAliasGuards actionOnly)),
        ("left", toJson (showA a)), ("right", toJson (showA b)),
        ("spikeLifted", toJson (showA s))]

def main : List String → IO Unit
  | ["--experimental-fixtures"] => runFixtures false
  | ["--experimental-fixtures", "fixture"] => runFixtures true
  | "--experimental-extract" :: seed :: graphs :: spec :: model :: ir :: parts =>
      extract graphs spec model ir parts seed
  | _ => throw (IO.userError "experimental lowering-six fixtures or extraction required")
