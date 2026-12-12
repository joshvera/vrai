import Pipeline.Ledger

namespace Pipeline.Ledger
open Pipeline.Surface Pipeline.Surface.Tr
open Lean (Json toJson)

def observe (g : Graph) (m : String) : Except String Json := do
  let r ← requests g m
  let fe := Tr.Frontend.tr g
  let fields := [("model", toJson m), ("settings", toJson r.settings),
    ("stateless", toJson r.stateless), ("checked", toJson (checkModel g m))]
  match accept g m with
  | .error e => return Json.mkObj (fields ++ [("ok", toJson false), ("error", toJson e)])
  | .ok t =>
    let M := t.model.M
    let st ← Front.run g m
    let refs ← r.claims.filter (·.kind == .refinement) |>.mapM fun p => do
      let some recd := st.refined[p.index]? | throw "missing spec"
      let info := [("index", toJson p.index), ("mapping", toJson recd.map),
        ("init", toJson recd.init), ("next", toJson recd.next)]
      match fe.refined m p.index with
      | .error e => return Json.mkObj (info ++ [("error", toJson e)])
      | .ok a => return Json.mkObj (info ++ [("plain", toJson (M.plain && a.spec.plain)),
          ("specFairness", toJson a.spec.fairness.length), ("proved", toJson (checkOne g m r t p)),
          ("refuted", toJson (checkElabRefine fe m p.index (plainly2 refuteRefineN)))])
    let (line, ok) := if needsLive r then propsLine fe m else ("null", false)
    return Json.mkObj (fields ++ [("ok", toJson true), ("ignored", toJson t.ignored),
      ("translated", toJson (t.props.map Prod.fst)), ("unsupported", toJson t.propErrs),
      ("fairness", toJson M.fairness.length), ("refs", toJson refs),
      ("admitted", toJson (!(initsC M).isEmpty)), ("safety", toJson (safety r t)),
      ("verdict", verdictLine fe m), ("props", ← Json.parse line), ("passed", toJson ok)])

def evidence (path : String) (models : List String) : IO UInt32 := do
  let g ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= _root_.Surface.decodeGraph)
  let src ← IO.ofExcept (inventory g)
  let rows ← IO.ofExcept (models.mapM (observe g))
  IO.println (Json.mkObj [("inventory", src), ("rows", toJson rows)]).compress
  return 0

def run (args : List String) : IO UInt32 := do
  try
    let exe ← IO.appPath
    let dir ← if exe.fileName == some "lean" then IO.currentDir
      else IO.FS.realPath (exe.parent.getD "." / ".." / ".." / "..")
    let driver := dir / ".." / ".." / "ci" / "ledger.py"
    let child ← IO.Process.spawn { cmd := "python3", args :=
      #[driver.toString, exe.toString, (dir / "Main.lean").toString] ++ args.toArray }
    let code ← child.wait
    return if [0, 1, 15].contains code then code else 150
  catch e =>
    IO.eprintln (toString e)
    return 150

end Pipeline.Ledger
