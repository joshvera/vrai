import Pipeline.Ledger

namespace Pipeline.Ledger
open Pipeline.Surface Pipeline.Surface.Tr
open Lean (Json toJson)

/-- Spock reports a range failure by the outer state field and its declared
type. Use the checked field names and bound spelling, never a name prefix. -/
private def hasRange (st : Checked) (seen : List Nat) : Nat → Front.CTy → Bool
  | 0, _ => false
  | n + 1, ty =>
    let go := hasRange st seen n
    match ty with
    | .range .. => true
    | .option t | .set t | .seq t => go t
    | .map k v => go k || go v
    | .tuple ts => ts.any go
    | .def_ i =>
      if seen.contains i then false else
      let fieldRange := hasRange st (i :: seen) n
      match st.types[i]? with
      | some { kind := .struct fs, .. } => fs.any (fieldRange ·.ty)
      | some { kind := .variant cs, .. } => cs.any fun c => c.fields.any (fieldRange ·.ty)
      | _ => false
    | _ => false

private def typeNames (st : Checked) : Except String (List String) := do
  let some (.def_ i) := st.stateTy | return []
  let some { name, kind := .struct fs } := st.types[i]? | return []
  (fs.filter (hasRange st [] Front.layDepth ·.ty)).mapM fun f => do
    let (ty, _) ← ((_root_.Surface.Check.showTy f.ty).run st).mapError (·.msg)
    return s!"{name}.{f.name}: {ty}"

def observe (g : Graph) (m : String) : Except String Json := do
  let r ← requests g m
  let fe := Tr.Frontend.tr g
  let st ← Front.run g m
  let assumptions := ((setting st "assumptions").map Tr.listOf).getD []
  let names ← assumptions.mapM fun e => do return (← refFn st e).2.2
  let fields := [("model", toJson m), ("settings", toJson r.settings),
    ("typeNames", toJson (← typeNames st)), ("assumptions", toJson names),
    ("stateless", toJson r.stateless), ("checked", toJson (checkModel g m))]
  if !r.aligned then
    return Json.mkObj (fields ++ [("ok", toJson false),
      ("error", toJson "spec expansion disagrees with source resolution")])
  match accept g m with
  | .error e => return Json.mkObj (fields ++ [("ok", toJson false), ("error", toJson e)])
  | .ok t =>
    let M := t.model.M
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
  return true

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
