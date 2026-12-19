import LostUpdateControls
import Pipeline.Surface.Tr.Model

/- The old checker and translation are an experimental oracle only.
No module containing a verdict theorem imports this file. -/
namespace F0029.LostUpdate.Differential
open TypedTLA Machine Machine.Controls Controls Pipeline

def plain (g : _root_.Surface.Graph) (name : String) :=
  (_root_.Surface.Check.checkModel g name false).toOption.isSome

def reference (g : _root_.Surface.Graph) (name : String) : Option (Ty × Model) := do
  let st ← (_root_.Surface.Check.checkModel g name true).toOption
  let t ← (Pipeline.Surface.Tr.trModel st).toOption
  return (t.S,t.M)

def observations (m : Model) (v : Val) := m.invs.map (m.ev (Model.env v))

def agree (a b : Model) (fuel := 32) : Bool :=
  let xs := (SearchK.search a fuel).toList
  let tr := findBad a fuel
  a.plain && b.plain && a.deadlock == b.deadlock &&
    decide (a.evA (fun _ => none) a.init = b.evA (fun _ => none) b.init) &&
    decide (xs = (SearchK.search b fuel).toList) &&
    xs.all (fun v => decide (a.evA (Model.env v) a.next = b.evA (Model.env v) b.next) &&
      decide (observations a v = observations b v)) &&
    verifyK a fuel == verifyK b fuel && decide (tr = findBad b fuel) &&
    replayErr a tr == replayErr b tr && replayDead a tr == replayDead b tr &&
    a.invs.length == b.invs.length &&
    (List.range a.invs.length).all (fun i => replayInv a tr i == replayInv b tr i)

def compareBoth (g : _root_.Surface.Graph) : Bool :=
  ["one_proc","two_procs"].all fun name =>
    plain g name && match produce g name, reference g name with
    | some c, some (t,m) => decide (c.source.plan.state.core = t) && agree c.model m
    | _,_ => false

#guard compareBoth graph
#guard (SearchK.search one.model 32).toList.length == 3 &&
  (SearchK.search two.model 32).toList.length == 13
#guard compareBoth (twice graph)
#guard compareBoth (reversed graph)
#guard compareBoth (constantPredicate graph true)
#guard compareBoth (constantPredicate graph false)
#guard compareBoth (counter graph 9223372036854775807 1)
#guard !agree one.model two.model
#guard (Machine.Controls.result (twice graph)).any fun m => !agree m two.model

-- Order is a visible coverage gap. The reference accepts both models.
#guard ["one_proc","two_procs"].all fun name =>
  plain (swapEntries graph) name && (reference (swapEntries graph) name).isSome &&
  (produce (swapEntries graph) name).isNone

def altered (seed : Nat) :=
  counter graph (Int.ofNat ((seed * 17 + 3) % 64)) (Int.ofNat ((seed * 29 + 11) % 7))

#guard (List.range 64).all (fun seed => compareBoth (altered seed))

end F0029.LostUpdate.Differential
