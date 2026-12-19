import FiniteFiles
import ModelConstraints
import Pipeline.Surface.Tr.Model

/- An observational test only. No certificate imports the reference frontend. -/
namespace F0029.G2
open Machine Pipeline TypedTLA

private def duplicated : Layout :=
  let tag := fun owner => ("Done", {
    name := "Done", field := none, arg := .bool, inject := Term.brand owner, owner := owner : Machine.Tag })
  { atom := "", variants := [], owner := "State", outer := none, fields := [],
    tags := [tag "Loop",tag "Client"] }

#guard (duplicated.tagFor "Done").isNone
#guard (duplicated.tagFor "Done" (some "Other")).isNone
#guard (duplicated.tagFor "Done" (some "Client")).map Tag.owner == some "Client"

-- An unused binding must still check its RHS against the annotation.
private def checkedLet (ty : String) : Bool := Id.run do
  let sp := _root_.Surface.Span.mk 0 1
  let stmt := _root_.Surface.Stmt.let_ (.mk (.path ⟨[⟨"x",sp⟩],sp⟩) sp)
    (some (.mk (.path ⟨[⟨ty,sp⟩],sp⟩ []) sp)) (.mk (.int 1) sp) sp
  let some v := expression duplicated false [] (some .bool)
    (.mk (.block (.mk [stmt] (.mk (.bool true) sp) sp)) sp) | return false
  return (checkGlobal ⟨"f",[],.bool,v⟩).isSome

#guard checkedLet "Int"
#guard !checkedLet "Bool"

private def rejectBadLink (g : _root_.Surface.Graph) (n : String) : IO Unit := do
  let [f,d] := g.files | return
  if (produce {g with files := [f,{d with path := "other/" ++ d.path}]} n).isSome then
    throw (IO.userError "accepted a dependency outside the selected root")
  let some h := Frame.selectInput g n | throw (IO.userError "missing frame")
  let _ :: b :: _ := h.domains | return
  let [u] := f.ast.items.filterMap (fun | .use u => some u | _ => none)
    | throw (IO.userError "missing import")
  let [.type x _ sp] := u.givens | throw (IO.userError "missing type binding")
  let other := {u with givens := [.type x (.mk (.path ⟨[b.name],sp⟩ []) sp) sp]}
  let items := f.ast.items.map fun | .use _ => .use other | i => i
  if (produce {g with files := [{f with ast := ⟨items⟩},d]} n).isSome then
    throw (IO.userError "accepted a different primary carrier")

def compare (g : _root_.Surface.Graph) (n : String) : IO Unit := do
  let key := g.entry ++ " " ++ n
  let (a,ty,load) ← match produce g n, produceConstrained g n with
    | some c,none => pure (c.model,c.source.plan.state.core,c.load)
    | none,some c => pure (c.model,c.source.base.plan.state.core,c.base.load)
    | _,_ => throw (IO.userError s!"{key}: expected exactly one producer")
  rejectBadLink g n
  let .ok _ := _root_.Surface.Check.checkModel g n false
    | throw (IO.userError s!"{key}: plain checker refused")
  let .ok st := _root_.Surface.Check.checkModel g n true
    | throw (IO.userError s!"{key}: recording checker refused")
  let .ok r := Pipeline.Surface.Tr.trModel st
    | throw (IO.userError s!"{key}: reference translation refused")
  let b := r.M
  let closed := fun (m : Model) => m.assumes.map (m.ev (fun _ => none))
  unless {a with constraints := []}.plain && {b with constraints := []}.plain &&
      a.constraints.length == b.constraints.length && a.deadlock == b.deadlock && decide (r.S = ty) &&
      load == .ready && decide (closed a = closed b) && a.invs.length == b.invs.length do
    throw (IO.userError s!"{key}: policy, type or assumptions")
  let initial := a.evA (fun _ => none) a.init
  unless !initial.2 && !initial.1.isEmpty && decide (initial = b.evA (fun _ => none) b.init) do
    throw (IO.userError s!"{key}: initialization")
  -- Announcement followed by up to four ticks enables rechecking.
  let depth := match g.entry with
    | "stale_shrink.spock" => 5
    | "spanning.spock" | "echo.spock" => 32
    | _ => 1
  let frontier := fun (m : Model) =>
    if m.plain then (SearchK.search m depth).toList
    else (Tree.search Val.cmp (succsC m) (sortVals (initsC m)) depth).toList
  let states := frontier a
  unless !states.isEmpty && decide (states = frontier b) do
    throw (IO.userError s!"{key}: frontier")
  for v in states do
    let observe := fun (m : Model) => m.invs.map (m.ev (Model.env v))
    unless decide (observe a = observe b) && decide (a.evA (Model.env v) a.next = b.evA (Model.env v) b.next) do
      throw (IO.userError s!"{key}: predicate or successor mismatch")
    unless a.constraints.isEmpty do
      for w in v :: (a.evA (Model.env v) a.next).1 do
        let tests := fun (m : Model) => (m.stateIn w,(m.constraints ++ m.invs).map (m.ev (Model.env w)))
        unless decide (tests a = tests b) do throw (IO.userError s!"{key}: state constraint mismatch")
  IO.println s!"{key}: {initial.1.length} starts, compared {states.length} states"

#eval show IO Unit from do
  let (_,g,n) ← Finite.input
  compare g n

end F0029.G2
