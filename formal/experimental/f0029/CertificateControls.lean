import CertificateChunks
import Std.Data.TreeMap

namespace F0029.Certificate
open Pipeline TypedTLA

/-- Count occurrences (including duplicates), independently of scheduling.
Pick a cross-block target outside init and remove it from the whole tree.
The originating state must still be present, and fail its local check. -/
def inspectPlan (m : Model) (t : VTree) : Option (Nat × Nat) := do
  let widths := plan m t
  let mut rest := t.toList
  let mut owner : Std.TreeMap Val Nat compare := {}
  for n in widths, i in [:widths.size] do
    guard (n > 0 && n ≤ rest.length)
    for v in rest.take n do
      guard (!owner.contains v)
      owner := owner.insert v i
    rest := rest.drop n
  guard (rest.isEmpty && widths.size > 1 && (plan m t 320).size > widths.size)
  let mut steps := 0
  let mut cross := 0
  let mut witness : Option (Val × Val) := none
  let starts := (m.evA (fun _ => none) m.init).1
  for v in t.toList do
    let i ← owner.get? v
    for w in (m.evA (Model.env v) m.next).1 do
      steps := steps + 1
      let j ← owner.get? w
      if i != j then
        cross := cross + 1
        if witness.isNone && !(starts.any fun s => decide (s = w)) then
          witness := some (v,w)
  let (v,w) ← witness
  let short : VTree := Tree.ofList (t.toList.filter (fun s => decide (s ≠ w)))
  guard (checkGlobal m short && short.mem v && !short.mem w &&
    checkAt m t v && !checkAt m short v && !checkTree m short)
  return (steps,cross)

end F0029.Certificate
