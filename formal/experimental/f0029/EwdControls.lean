import EwdInput
import LostUpdateControls
import CohortRefusals

namespace F0029.Cohort.Ewd
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def editUse (change : Surface.UseItem → Surface.UseItem) :=
  Machine.Controls.editItems ewd840 (·.map fun
    | .use u => .use (change u)
    | x => x)

def foreign (change : Surface.SourceFile → Surface.SourceFile) :=
  {ewd840 with files := ewd840.files.take 1 ++ ewd840.files.tail.map change}

def missing := editUse fun u => {u with givens := []}
def repeated := editUse fun u => {u with givens := u.givens ++ u.givens}
def wrongUnit := foreign fun f => {f with module := some "different"}
def wrongFile := foreign fun f => {f with path := ewd840.entry}
def badActual := editUse fun u =>
  {u with givens := u.givens.map fun
    | .const n (.mk _ s) t => .const n (Raw.path ⟨"UNBOUND",s⟩ s s) t
    | x => x}

def wrongOwner := Machine.Controls.change ewd840 "as_td" fun f =>
  match f.ret with
  | .mk (.path ⟨[u,r],s⟩ []) t =>
    {f with ret := .mk (.path ⟨[{u with text := "other"},r],s⟩ []) t}
  | _ => f

def wrongField := LostUpdate.Controls.changeRecord ewd840 "as_td" "active" fun
  | .mk _ s => .mk (.bool false) s

-- An unused imported constant still participates in loading.
def unused (z : Int) := foreign fun file =>
  let items : List Surface.Item := file.ast.items.flatMap fun
    | .const c =>
      if c.name.text == "N" then
        let sp : Surface.Span := ⟨100000,100004⟩
        let rhs := Surface.Expr.mk (.binary .div (.mk (.int 1) ⟨100000,100001⟩)
          (.mk (.int z) ⟨100003,100004⟩)) sp
        [.const c,.const {c with name := ⟨"EXTRA",⟨99994,99999⟩⟩,value := some rhs,span := sp}]
      else [.const c]
    | x => [x]
  {file with ast := ⟨items⟩}

theorem refusals :
    refused missing "json" (.constant "N") = true ∧
    refused repeated "json" .declarations = true ∧
    refused wrongUnit "json" .units = true ∧
    refused wrongFile "json" .units = true ∧
    refused badActual "json" .units = true ∧
    refused wrongOwner "json" (.function "as_td") = true ∧
    refused wrongField "json" .evidence = true ∧
    refused ewd840 "ring_of_3" .frame = true := by decide +kernel

#guard (produce (unused 0) "json").any fun c =>
  c.load == .constantFault "sync_termination_detection::EXTRA" && c.source.load == c.load &&
    decide (c.source.initial = ([],true)) && (c.model.evA (fun _ => none) c.model.init).2
#guard (produce (unused 1) "json").any fun c =>
  c.load == .ready && c.source.load == c.load && decide (c.source.initial = ring4.source.initial)

-- A second actual gives the two declarations named N different
-- values. Resolving Node against the entry N would produce four nodes.
def splitScope (k : Int) :=
  let span := fun n => Surface.Span.mk (110000+n) (110001+n)
  let id := fun n => Surface.Ident.mk "WIDTH" (span n)
  let g := editUse fun u => {u with givens := u.givens.map fun
    | .const x _ s => .const x (Raw.path (id 1) (span 1) (span 1)) s
    | x => x}
  let add := fun (f : Surface.SourceFile) =>
    let items : List Surface.Item := f.ast.items.flatMap fun
      | .const c => [.const c,.const {c with name := id 2,span := span 3}]
      | .model m =>
        let x := Surface.ModelEntry.const (id 4) (.mk (.int k) (span 5)) (span 6)
        [.model {m with entries := x :: m.entries}]
      | i => [i]
    {f with ast := ⟨items⟩}
  {g with files := (g.files.take 1).map add ++ g.files.tail}

def splitRing : Checked (splitScope 2) "json" :=
  (produce (splitScope 2) "json").get (by decide +kernel)

theorem distinct_scopes :
    splitRing.constants =
      [("N",.ok (.int 4)),("WIDTH",.ok (.int 2)),("sync_termination_detection::N",.ok (.int 2)),
        ("sync_termination_detection::NODES",.ok (.set [.int 0,.int 1]))] ∧
    splitRing.source.constants = splitRing.constants := by
  exact ⟨by decide +kernel,(constantValues splitRing.proof.constants).symm⟩

#print axioms distinct_scopes

-- A black token must remain black after passing an idle white node.
def forget := LostUpdate.Controls.changeRecord ewd840 "pass_token" "tcolor" fun
  | .mk _ s => Raw.path ⟨"White",s⟩ s s

def broken : Checked forget "json" := (produce forget "json").get (by decide +kernel)
def white := Val.inl (.bool false)
def nodeState (pos : Int) (token : Val) :=
  let keys := [0,1,2,3]
  Val.pair (.map (keys.map fun k => (.int k,.bool (k == 3))))
    (.pair (.map (keys.map fun k => (.int k,white))) (.pair (.int pos) token))
def trace := [nodeState 0 white,nodeState 1 (.inr (.bool false))]

theorem token_failure :
    Prepared broken keys ["n_assumption"] ["inv"] 1 false ∧
    broken.Violation trace 0 ∧ replayErr broken.model trace = false ∧
    isTraceB ring4.model trace = false := by
  exact ⟨prepare _ (by decide +kernel),broken.violation (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

#print axioms refusals
#print axioms token_failure
end F0029.Cohort.Ewd
