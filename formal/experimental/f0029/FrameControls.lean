import Frame
import Surface.Json
import Pipeline.Surface.GenG.LostUpdate

namespace F0029.Frame.Controls
open Surface

def exported := Lean.Json.parse Pipeline.Surface.GenG.lostUpdate >>= Surface.decodeGraph

def check (g : Graph) (name : String) (labels : List String) : Bool :=
  match produce g name with
  | .error _ => false
  | .ok c =>
    let h := c.header
    h.carrier.text == "Proc" && h.labels.map (·.text) == labels &&
    h.init.key == ("State","init") && h.next.key == ("State","next") &&
    h.invs.map Ref.key == [("State","no_lost_update")] && !h.deadlock

#guard match exported with
  | .ok g => check g "one_proc" ["a"] && check g "two_procs" ["a","b"] &&
    (select g "missing").toOption.isNone
  | _ => false

def mutations (m : ModelItem) : Bool :=
  match m.entries with
  | [a, i, .set k v sp, .set p (.mk (.seq [r]) rs) ps, d] =>
    let n := ModelEntry.set k v sp
    let duplicate := ModelEntry.set p (.mk (.seq [r,r]) rs) ps
    let misplaced := read [a,n,i,duplicate,d]
    match misplaced, read [a,i,n,duplicate,d] with
    | .error e, .ok h =>
      e == .order 1 sp "init" "next" &&
      h.invs.map Ref.key == [("State","no_lost_update"),("State","no_lost_update")] &&
      ((read [a,i,n,duplicate]).toOption.any fun h => h.deadlock && h.invs.length == 2) &&
      (read [a,i,n,duplicate,d,d]).toOption.isNone
    | _,_ => false
  | _ => false

#guard match exported with
  | .ok g =>
    match g.files with
    | [f] =>
      let ms := f.ast.items.filterMap fun | .model m => some m | _ => none
      ms.length == 2 && ms.all mutations
    | _ => false
  | _ => false

-- Do not read the exporter verdict and never take the first of two
-- declarations with the same model name.
#guard match exported with
  | .ok g =>
    match g.files with
    | [f] =>
      let dup := { f with ast := ⟨f.ast.items ++ f.ast.items⟩ }
      check { g with models := [], lowered := [("one_proc",some "bad")] } "one_proc" ["a"] &&
      (produce { g with files := [dup] } "one_proc").toOption.isNone &&
      (produce { g with entry := "wrong" } "two_procs").toOption.isNone
    | _ => false
  | _ => false

#print axioms ref_iff
#print axioms refs_iff
#print axioms domains_read
#print axioms domains_exact
#print axioms tail_iff
#print axioms read_iff
#print axioms select_iff
#print axioms produce_iff
#print axioms Checked.request

end F0029.Frame.Controls
