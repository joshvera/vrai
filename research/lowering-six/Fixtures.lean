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

/-- Project the returned value of the right-only constructor alias out of the state. -/
def constructorAlias (id : String) (value changed : Expr) (v w : Val) : Fixture :=
  let finish (x : Var) : Action := .ret (.pair (.var x) (.boolLit false))
  ⟨id, .letAct "ctor" value (finish "ctor"),
    .letAct "ctor" value (.letAct "h" (.var "ctor") (finish "h")),
    .letAct "ctor" changed (.letAct "h" (.var "ctor") (finish "h")),
    [.pair v (.bool false)], [.pair w (.bool false)]⟩

/-- Project the `write` call out of the choice over keys, keeping its parameter alias. -/
def keyedWrite (id : String) : Fixture :=
  let chooseKey := Action.oneOf "key" (.setInsert (.intLit 0) .setEmpty)
  let write (x : Var) : Action := .ret (.add (.var x) (.intLit 1))
  ⟨id, chooseKey (write "key"),
    chooseKey (.letAct "write.k" (.var "key") (write "write.k")),
    chooseKey (.letAct "write.k" (.var "key") (.ret (.add (.var "write.k") (.intLit 2)))),
    [.int 1], [.int 2]⟩

def fixtureSet : List Fixture :=
  let cell (id : String) := constructorAlias id (.intLit 0) (.intLit 1) (.int 0) (.int 1)
  let requireState (x : Var) (tag : Int) :=
    Action.req (.eq (.var x) (.intLit tag)) (.ret (.var x))
  let byz := Fixture.mk "bcast_byz/no_bcast:init"
    (.letAct "computed" (.intLit 0) (requireState "computed" 0))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 0)))
    (.letAct "computed" (.intLit 0) (.letAct "s" (.var "computed") (requireState "s" 1)))
    [.int 0] []
  let chooseProcess := Action.oneOf "p" (.setInsert (.intLit 0) .setEmpty)
  let received (x : Var) := Action.ret (.pair (.var x) (.intLit 0))
  let folklore := Fixture.mk "bcast_folklore/four:next"
    (chooseProcess (received "p"))
    (chooseProcess (.letAct "receive.p" (.var "p") (received "receive.p")))
    (chooseProcess (.letAct "receive.p" (.var "p") (.ret (.pair (.var "receive.p") (.intLit 1)))))
    [.pair (.int 0) (.int 0)] [.pair (.int 0) (.int 1)]
  [cell "init_order/m:init",
   constructorAlias "keyed_log/mem:init" .seqEmpty (.seqSingle (.intLit 1)) (.seq []) (.seq [.int 1]),
   keyedWrite "keyed_log/mem:next",
   cell "keyed_log/tail:init",
   keyedWrite "keyed_log/tail:next",
   cell "two_counters/m:init",
   byz, folklore]

def renamed (a : Action) : Action := ((Spike.renA [] a).run 0).1

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

def runFixtures : IO Unit := do
  let c := Pipeline.Surface.elabCfg
  let env : ValEnv := fun _ => none
  for f in fixtureSet do
    let right := f.right
    let eval := evalActionM c env
    let proved := aeqA c [] []
    emit [("id", toJson f.id), ("spike", toJson (Spike.partA f.id f.left right).ok),
      ("proved", toJson (proved f.left right)),
      ("rightRenamed", toJson (proved f.left (renamed right))),
      ("controlSpike", toJson (Spike.partA f.id f.left f.control).ok),
      ("controlProved", toJson (proved f.left f.control)),
      ("witness", toJson (decide (eval f.left = (f.candidates, false) ∧
        eval right = (f.candidates, false) ∧ eval f.control = (f.controlCandidates, false) ∧
        f.candidates ≠ f.controlCandidates)))]
  -- The exploratory pass erases an unused alias to an undefined variable.
  let a := Action.ret (.intLit 0)
  let b := Action.letAct "unused" (.var "missing") a
  emit [("id", "undefined_alias"), ("spike", toJson (Spike.partA "undefined_alias" a b).ok),
    ("proved", toJson (aeqA c [] [] a b)),
    ("witness", toJson (decide (evalActionM c env a = ([.int 0], false) ∧
      evalActionM c env b = ([], true))))]

/-- Extract the actual comparison inputs. This repeats the spike's lift entry points from
`Spike.compareModel`, so its action can be inspected alongside the proved lift's. -/
def extract (graphs spec model ir : String) (parts : List String) : IO Unit := do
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
      emit [("part", toJson part), ("proved", toJson (eq a b)),
        ("spike", toJson (Spike.partA part s b).ok),
        ("spikeOnProvedPair", toJson (Spike.partA part a b).ok),
        ("leftRenamed", toJson (eq (renamed a) b)),
        ("rightRenamed", toJson (eq a (renamed b))),
        ("bothRenamed", toJson (eq (renamed a) (renamed b))),
        ("left", toJson (showA a)), ("right", toJson (showA b)),
        ("spikeLifted", toJson (showA s))]

def main : List String → IO Unit
  | ["--experimental-fixtures"] => runFixtures
  | "--experimental-extract" :: graphs :: spec :: model :: ir :: parts =>
      extract graphs spec model ir parts
  | _ => throw (IO.userError "experimental lowering-six fixtures or extraction required")
