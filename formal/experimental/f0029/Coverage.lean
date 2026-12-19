import Study
import SliceProof

namespace Study
open Surface Surface.Check F0029.Slice

-- Force translation, count visits rather than spans and keep rejections
-- separate. Replaying the same occurrence may legitimately count twice.
def coverage (file : String) : IO Unit := do
  let mut covered := 0
  let mut count := 0
  let mut branches := 0
  let mut later := 0
  let mut narrow := 0
  let mut retype := 0
  let mut locals := 0
  let mut mono := 0
  let mut bindings := 0
  for (g, m) in ← load file do
    if let .ok s := checkModel g m true then
      if !s.visits.isEmpty then covered := covered + 1
      for v in s.visits do
        count := count + 1
        if v.owner.isSome then mono := mono + 1
        if v.seed.isSome then later := later + 1
        if v.conversion == .narrow then narrow := narrow + 1
        if v.conversion == .retype then retype := retype + 1
        match v.plan.2.emit with
        | .ite .. => branches := branches + 1
        | .var .. => locals := locals + 1
        | .letIn .. => if v.conversion != .narrow then bindings := bindings + 1
        | _ => pure ()
  IO.println s!"{file} models={covered} visits={count} locals={locals} branches={branches} later={later} narrow={narrow} retype={retype} instance={mono} lets={bindings}"

#eval coverage "corpus.jsonl"
#eval coverage "fuzz.jsonl"
#eval coverage "focused.jsonl"
end Study
