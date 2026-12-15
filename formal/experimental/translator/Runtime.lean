import Probe

open Probe273

def exercise (g : Surface.Graph) : Except String Unit := do
  let r ← project g
  validate r "S::safe"
  -- Both requests inspect the very same accepted model and declaration.
  let .error "request" := validate r "S::allowed" | throw "request control failed"
  missingRecord g

def main : IO Unit := do
  let text ← IO.FS.readFile "graph.json"
  let g ← IO.ofExcept (decode text)
  IO.ofExcept (exercise g)
  IO.println "OBSERVED decoded demo S::safe recorded 0:450..457 declaration 0:279..283 index 0 full model equal"
  IO.ofExcept (exercise literal)
  IO.println "OBSERVED literal same checks and controls"
  IO.println "OBSERVED REJECT S::allowed request and unrecorded S::safe despite textual fallback"
