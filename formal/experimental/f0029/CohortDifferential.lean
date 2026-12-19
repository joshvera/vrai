import ModelDifferential
import CohortControls

namespace F0029.Cohort.Compare
open Machine Machine.Controls Controls TypedTLA LostUpdate.Differential

def compareRoots (g : Surface.Graph) (n : String) (depth : Nat) : Bool := Id.run do
  let some c := produce g n | return false
  let some (t,m) := reference g n | return false
  return plain g n && decide (t = c.source.plan.state.core) &&
    decide (closed c.model = closed m) && agree c.model m depth

def disks (d towers : Nat) := transform hanoi fun
  | .const x (.mk (.int _) s) sp =>
    .const x (.mk (.int (if x.text == "D" then d else towers)) s) sp
  | e => e

-- Vary both range endpoints. The D and N occurrences retain their
-- original positions, including the binder in each map initializer.
#guard (List.range 4).all fun i => (List.range 3).all fun j =>
  compareRoots (disks (i+1) (j+2)) "three_disks" 3

-- Fuzz the length and order of true, false and faulting requests. The
-- seeds enumerate all nonempty lists of length three over these choices.
def request (seed : Nat) :=
  match seed % 3 with
  | 0 => "never"
  | 1 => "broken"
  | _ => "value_nonempty"

#guard (List.range 27).all fun seed =>
  let g := assumptions [request seed,request (seed/3),request (seed/9)]
  compareRoots g "inductive" 6

def rejected (g : Surface.Graph) (n : String) :=
  !plain g n && (Surface.Check.checkModel g n true).toOption.isNone && (produce g n).isNone

#guard rejected partialStep "two_procs"
#guard rejected (assumptions ["missing"]) "inductive"
#guard rejected (unusedAlias (.mk (.bool true) (point 52))) "three_disks"
#guard (reference nbacc_ray97 "two").any fun (_,m) => badSender m .inl && badSender m .inr

-- Known F0028 §4a difference. The unreferenced, well-typed declaration
-- is absent from production's core initialization, but must fault here.
#guard compareRoots (unused (number 2)) "three_disks" 8
#guard (reference (unused divide) "three_disks").any fun (_,m) =>
  (produce (unused divide) "three_disks").any fun c =>
    !(m.evA (fun _ => none) m.init).2 && (c.model.evA (fun _ => none) c.model.init).2 &&
    c.load == .constantFault "UNUSED"

end F0029.Cohort.Compare
