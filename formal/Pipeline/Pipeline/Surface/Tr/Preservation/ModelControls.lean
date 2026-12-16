import Pipeline.Surface.Tr.Preservation.ModelExtension
import Pipeline.Surface.Tr.FragmentWitness

/-! Experimental F0019 / #249. A two-column state, a replaced action,
a replaced fairness list and a second extension inheriting both. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension.Controls
open _root_.Surface TypedTLA
open Witness (ident path ty receiver methodRef)

def result (pos n : Nat) (initial : Bool) : SExpr :=
  let keep : SExpr := if initial then .mk (.bool true) ⟨pos+15,pos+19⟩ else
    .mk (.field (.mk .selfValue ⟨pos+15,pos+19⟩) (ident "keep" (pos+20))) ⟨pos+15,pos+24⟩
  .mk (.struct (path "S" pos) [] [
    (ident "n" (pos+3),some (.mk (.int n) ⟨pos+6,pos+7⟩)),
    (ident "keep" (pos+9),some keep)] none) ⟨pos,pos+26⟩

def action (name : String) (pos n : Nat) : _root_.Surface.FnItem :=
  ⟨false,.action,ident name pos,if n == 0 then none else receiver (pos+8),[],ty "S" (pos+17),
    .mk [] (result (pos+21) n (n == 0)) ⟨pos+19,pos+49⟩,⟨pos-7,pos+49⟩,[]⟩

def fair (strong : Bool) (pos : Nat) : Entry :=
  let kind := if strong then "strongly_fair" else "weakly_fair"
  let call : SExpr := .mk (.call (Witness.ref kind (pos+12))
    [.mk none (methodRef "old" (pos+26) (pos+32))]) ⟨pos+12,pos+33⟩
  .set (ident "fairness" pos) (.mk (.seq [call]) ⟨pos+11,pos+34⟩) ⟨pos,pos+35⟩

def parent : ModelItem := ⟨ident "parent" 300,none,[
  .set (ident "init" 310) (methodRef "start" 317 325) ⟨310,326⟩,
  .set (ident "next" 330) (methodRef "old" 337 343) ⟨330,344⟩,
  fair true 350],⟨294,387⟩⟩

def child : ModelItem := ⟨ident "child" 400,some (ident "parent" 414),[
  .set (ident "next" 423) (methodRef "newStep" 430 440) ⟨423,441⟩,
  fair false 450],⟨394,487⟩⟩

def grand : ModelItem := ⟨ident "grand" 500,some (ident "child" 514),[
  .set (ident "deadlock" 523) (.mk (.bool false) ⟨534,539⟩) ⟨523,540⟩],⟨494,542⟩⟩

def file : _root_.Surface.File := ⟨[
  .struct ⟨ident "S" 7,[],[⟨ident "n" 11,ty "Int" 14,⟨11,17⟩⟩,
    ⟨ident "keep" 19,ty "Bool" 25,⟨19,29⟩⟩],[],⟨0,31⟩⟩,
  .impl { Witness.methods "val" with
    ty := ident "S" 37, span := ⟨32,278⟩
    items := [action "start" 50 0,action "old" 120 1,action "newStep" 190 2] },
  .model parent,.model child,.model grand]⟩

def graph : _root_.Surface.Graph :=
  let names := ["parent","child","grand"]
  ⟨"test.spock",".",names,names.map (·,none),[⟨"test.spock",some "test",file⟩]⟩

theorem one : Chain file child [parent] := by
  refine ⟨?_,rfl,.up rfl rfl ?_ (.root rfl),?_,?_,?_⟩
  · unfold distinct; decide +kernel
  · decide +kernel
  · decide
  · simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> decide +kernel
  · change ∀ m ∈ [child], _
    simp only [List.mem_singleton]
    rintro _ rfl
    decide +kernel

theorem two : Chain file grand [child,parent] := by
  refine ⟨one.unique,rfl,.up rfl rfl ?_ (.up rfl rfl ?_ (.root rfl)),?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide
  · change ∀ m ∈ [parent,child,grand], _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl) <;> decide +kernel
  · change ∀ m ∈ [child,grand], _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> decide +kernel

def schema : Schema := ⟨"S",[],[("n",.int),("keep",.bool)]⟩
def row (n : Int) (b : Bool) : Record := [("n",.int n),("keep",.bool b)]
def pair (n : Int) (b : Bool) : Val := .pair (.int n) (.bool b)

def out (M : Pipeline.Model) (b : Bool) :=
  M.evA (Pipeline.Model.env (pair 7 b)) M.next

def packing : Packing (Int × Bool) where
  row := fun d => row d.1 d.2
  encode := fun d => pair d.1 d.2
  consistent := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    simp [row] at eq
    rw [eq.1,eq.2]

/-- Check the actual semantic postcondition, independently of the
executable oracle below. Neither the old row nor a scalar can be a
successor of the child, even alongside the correct row. -/
theorem onlyChild {M : Pipeline.Model}
    (ok : Preserved file (direct (compose [parent,child])) (fragment schema) packing M)
    {v : Val} (hit : M.Next (pair 7 true) v) : v = pair 2 true := by
  obtain ⟨raw,⟨i,b⟩,src,mem,rfl⟩ := (ok.next (7,true) v).mp hit
  have eq : ([row 2 true],false) = raw := Option.some.inj src
  rw [← eq] at mem
  exact packing.consistent (i,b) (2,true) (List.mem_singleton.mp mem)

theorem rejectOld {M : Pipeline.Model}
    (bad : M.Next (pair 7 true) (pair 1 true)) :
    ¬ Preserved file (direct (compose [parent,child])) (fragment schema) packing M := by
  intro ok
  have eq := onlyChild ok bad
  simp [pair] at eq

theorem rejectDropped {M : Pipeline.Model}
    (bad : M.Next (pair 7 true) (.int 2)) :
    ¬ Preserved file (direct (compose [parent,child])) (fragment schema) packing M := by
  intro ok
  have eq := onlyChild ok bad
  contradiction

def exactly (n : Int) (b : Bool) : List Val × Bool → Bool
  | ([.pair (.int i) (.bool k)],false) => i == n && k == b
  | _ => false

def checked (layers : Models) (name : String) (n : Int) (strong deadlock : Bool) :
    Except String Pipeline.Model := do
  let st ← Front.run graph name
  let t ← trModel st
  let M := t.M
  let q := direct (compose layers)
  unless M.deadlock == deadlock && M.fairness.map (·.strong) == [strong] do
    throw s!"{name}: wrong deadlock or fairness"
  unless exactly 0 true (M.evA (fun _ => none) M.init) &&
      decide (observe file q (fragment schema) "init" none = some ([row 0 true],false)) do
    throw s!"{name}: missing inherited initial state"
  for b in [false,true] do
    unless exactly n b (out M b) && decide (observe file q (fragment schema) "next"
        (some (row 7 b)) = some ([row n b],false)) do
      throw s!"{name}: wrong successor or inherited column"
  return M

/-- A child inherits a spec and replaces an unrelated direct setting. -/
def specChild : Except String Unit := do
  let g := Witness.graph "val"
  let leaf := { grand with base := some (ident "demo" 514) }
  let st ← Front.run { g with
    models := g.models ++ ["grand"]
    lowered := g.lowered ++ [("grand",none)]
    files := g.files.map fun f => { f with ast := ⟨f.ast.items ++ [.model leaf]⟩ } } "grand"
  let t ← trModel st
  let ([.int 7],false) := t.M.evA (Pipeline.Model.env (.int 7)) t.M.next
    | throw "lost inherited spec behavior"
  unless !t.M.deadlock && t.M.constraints.length == 1 && t.M.invs.length == 1 do
    throw "lost explicit settings alongside inherited spec"

def controls : Except String Unit := do
  specChild
  let base ← checked [parent] "parent" 1 true true
  let ext ← checked [parent,child] "child" 2 false true
  let _ ← checked [parent,child,grand] "grand" 2 false false
  let both := { ext with next := .any [base.next,ext.next] }
  let ([.pair (.int 1) (.bool true),.pair (.int 2) (.bool true)],false) := out both true
    | throw "unexpected extra-action control"
  if exactly 2 true (out both true) then throw "accepted shadowed action"
  let missing := { ext with next := .ret (.intLit 2) }
  let ([.int 2],false) := out missing true | throw "unexpected field-loss control"
  if exactly 2 true (out missing true) then throw "accepted missing field"

#eval show IO Unit from do
  if let .error msg := controls then throw (IO.userError msg)
  IO.println "Verified model extension at three depths and with an inherited spec. Rejected both mutants."

end Pipeline.Surface.Tr.Fragment.Preservation.Extension.Controls
