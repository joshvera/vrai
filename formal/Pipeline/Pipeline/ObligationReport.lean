import Pipeline.Obligations
import Pipeline.Surface.Tr.Reading

/-! Opt-in evidence on one selected ordinary model. This module never
changes the fairness list read by the default or refinement checkers. -/

namespace Pipeline.Obligations
open TypedTLA
open Pipeline.Surface.Tr
open Lean (Json toJson)
open LeslieSim (LGraph)

private def loc (unit : Nat) (e : SExpr) := s!"{unit}:{e.sp.lo}-{e.sp.hi}"

/-- Empty nested families retain their position alongside real instances. -/
private abbrev InstanceRow (Γ : TyEnv) (S : TypedTLA.Ty) :=
  String × Option (TFair .empty Γ S × Option TypedTLA.Expr)

/-- Traverse the source before expansion loses the occurrence and binder index.
Use the ordinary typed action translator for each leaf. The view runs on
a full state in its own environment, outside the action's local bindings. -/
private def expand (S : TypedTLA.Ty) :
    Nat → (Γ : TyEnv) → Cx → String → SExpr →
    E (List (InstanceRow Γ S))
  | 0, _, _, _, _ => fuelErr
  | fuel+1, Γ, cx, path, e => do
    match e with
    | .mk (.seq []) _ => return [(s!"{path}@{loc cx.unit e}", none)]
    | .mk (.seq es) _ =>
      return (← es.zipIdx.mapM fun (a,i) => expand S fuel Γ cx s!"{path}[{i}]" a).flatten
    | .mk (.block (.mk [] tail _)) _ | .mk (.quant .all [] (.mk [] tail _)) _ =>
      expand S fuel Γ cx path tail
    | .mk (.path p) _ =>
      let key := pathKey cx.st cx.unit p
      let some (f, u) := cx.st.fnDefs.get? key | throw s!"unresolved fairness {key}"
      if f.selfParam.isSome || !f.params.isEmpty then throw s!"fairness {key} takes parameters"
      let .mk [] tail _ := f.body | throw "statements in fairness"
      expand S fuel Γ { cx with unit := u, key, fn := cx.freshScope f.name.text }
        s!"{path}@{loc cx.unit e}/{key}" tail
    | .mk (.quant .all (.mk pat dom _ :: bs) body) sp =>
      let (d, c, _) ← binderDom 1000 .empty Γ cx pat.sp dom
      let t ← setElem "fairness" d.ty
      let (v, lets, cx') ← bindPat (Φ := .empty) 1000 (cx.quantScope pat) pat c t
      unless lets.isEmpty do throw "pattern in fairness"
      let elems : List (Tm .empty Γ t) ← closedElems "fairness" t d.tm.e
      let inner ← expand S fuel (Γ.extend v t) cx' path (.mk (.quant .all bs body) sp)
      if elems.isEmpty then return [(s!"{path}@{loc cx.unit e}/{v}", none)]
      return (← elems.zipIdx.mapM fun (x,i) => do
        let .ok value := evalM Pipeline.Surface.elabCfg .empty (fun _ => none) x.e | throw "fairness literal"
        return inner.map fun (site, row) =>
          (s!"{site}/{v}[{i}]={reprStr value}", row.map fun (f, view) =>
            (⟨f.strong, Ta.letAct v x f.act⟩, view))).flatten
    | .mk (.call op args) sp =>
      let (a, rest) ← match args with
        | .mk none a :: rest => pure (a, rest)
        | [named, .mk none a] => pure (a, [named])
        | _ => throw "missing fairness action"
      let [f] ← trFair S 1000 Γ cx (.mk (.call op [.mk none a]) sp)
        | throw "expected a single fairness action"
      let view ← match rest with
        | [] => pure none
        | [.mk (some label) (.mk (.closure [.mk x _ _] body) _)] => do
          unless label.text == "changes" do throw "unknown fairness option"
          -- Check.Model.fairnessIn gives changes its own fresh formula body.
          let scope : Cx := { st := cx.st, unit := cx.unit, key := cx.key, fn := "changes" }
          let term ← tr 1000 .empty (Model.selfTy S) (scope.bindVar x.text "self") body
          pure (some term.tm.e)
        | _ => throw "unsupported fairness view"
      let key := match a with
        | .mk (.path p) _ => pathKey cx.st cx.unit p
        | _ => "closure"
      return [(s!"{path}@{loc cx.unit e}/{key}", some (f, view))]
    | _ => throw s!"unsupported fairness at {loc cx.unit e}"

/-- Keep the parent even if a binder has zero instances. -/
private def requests (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) :
    E (List String × List (String × TFair .empty (Model.selfTy S) S × Option TypedTLA.Expr)) := do
  let some e := setting st "fairness" | return ([], [])
  if (listOf e).isEmpty then return ([s!"fairness@{e.sp.lo}"], [])
  let cx : Cx := { st, unit := (← behaviorOf st).unit, fn := "fair", self := some "self" }
  let mut empty := []
  let mut rows := []
  for (ref,i) in (listOf e).zipIdx do
    let path := s!"fairness[{i}]"
    let fs ← (expand S 1000 (Model.selfTy S) cx path ref).mapError
      (fun msg => s!"{path}@{loc cx.unit ref}: {msg}")
    for (site, row) in fs do
      match row with
      | none => empty := site :: empty
      | some (f, v) =>
        rows := (site, f, v) :: rows
  return (empty.reverse, rows.reverse)

/-- BFS supplies a candidate predecessor for each node. Neither ordering
nor completeness is trusted by validates. -/
def discover (M : Model) (limit : Nat) : E (Space × Array (List Val)) := do
  let states ← searchC M limit
  if states.length > limit then throw "state limit"
  let mut ix : Std.TreeMap Val Nat compare := {}
  for (s,i) in states.zipIdx do ix := ix.insert s i
  let d : Space := ⟨states, fun s => (ix.get? s).getD states.length⟩
  let mut paths : Array (List Val) := Array.replicate states.length []
  let mut seen := Array.replicate states.length false
  for s in initsC M do seen := seen.setIfInBounds (d.ix s) true
  for (s,i) in states.zipIdx do
    let parent := s :: paths.getD i []
    for t in succsC M s do
      let j := d.ix t
      unless seen.getD j false do
        paths := paths.setIfInBounds j parent
        seen := seen.setIfInBounds j true
  unless validates M d paths do throw "incomplete graph or invalid prefix"
  return (d, paths)

structure Evidence where
  model : Model
  space : Space
  paths : Array (List Val)
  rules : List Rule
  sites : List String
  g : LGraph (Fin rules.length)
  live : Array Bool

namespace Evidence

def build (M : Model) (r : Reading) (d : Space) (paths : Array (List Val))
    (rows : List (String × Rule)) : Evidence :=
  let rules := rows.map Prod.snd
  let g := graph M r d rules
  ⟨M, d, paths, rules, rows.map Prod.fst, g, good g (strength rules) (List.finRange _)⟩

variable (e : Evidence)

def indices := List.range e.g.size
def keys := List.finRange e.rules.length
def fairAt (i : Nat) := e.live.getD i false
def closed := e.indices.all e.fairAt

theorem closed_iff {M : Model} {d : Space} {paths : Array (List Val)}
    (r : Reading) (rows : List (String × Rule)) (h : validates M d paths = true) :
    (build M r d paths rows).closed = true ↔ Extends M r (rows.map Prod.snd) :=
  closure_iff r _ h

def trace (i : Nat) : List Nat :=
  ((e.space.val i :: e.paths.getD i []).map e.space.ix).reverse

/-- WF activation needs a fair suffix wholly in enabled states. SF
activation on a fair run is equivalent to infinitely many takes. Make
the selected helper always enabled to require precisely that. -/
def activationCore (k : Fin e.rules.length) : Array Bool :=
  let sf := strength e.rules
  let g := if sf k then { e.g with en := fun j i => j == k || e.g.en j i } else e.g
  let seed := g.marks fun i => sf k || e.g.en k i
  g.core sf e.keys (g.size + 1) seed

def fairnessRows : List Json :=
  e.keys.map fun k =>
    let enabled := e.indices.filter (e.g.en k)
    let taken := e.indices.flatMap fun i =>
      ((List.range (e.g.deg i)).filter (e.g.hb k i)).map fun j => [i, e.g.tgt i j]
    let core := e.activationCore k
    Json.mkObj [("site", toJson (e.sites.getD k.val "")), ("index", toJson k.val),
      ("strong", toJson (strength e.rules k)), ("projected", toJson e.rules[k.val].view.isSome),
      ("enabled", toJson enabled), ("taken", toJson taken),
      ("subAction", toJson (enabled.all fun i =>
        (List.range (e.g.deg i)).any (e.g.hb k i))),
      ("activationCore", toJson (e.indices.filter fun i => core.getD i false)),
      ("activation", toJson (if core.any id then "witnessed" else "absent"))]

def mask (ρ : ValEnv) (p : TypedTLA.Expr) : E (Array Bool) := do
  let mut values := #[]
  for s in e.space.states do
    let .ok (.bool b) := e.model.ev (stEnv ρ s) p | throw "undefined state predicate"
    values := values.push b
  return values

/-- A fair suffix avoiding Q forever. Restrict both the recurrent core
and the stem to it. The labels still see edges leaving the restriction. -/
private def avoiding {κ : Type} (graph : LGraph κ) (sf : κ → Bool) (ks : List κ)
    (q : Array Bool) : Array Bool :=
  let keep i := !q.getD i false
  let g := graph.restrict keep
  let core := g.core sf ks (g.size+1) (g.marks keep)
  g.back (g.size+1) core

def avoids := avoiding e.g (strength e.rules) e.keys

def findHit (initial fair : Bool) (p : Array Bool) : Option Nat :=
  (e.space.states.find? fun s =>
    (!initial || memB s (initsC e.model)) && (!fair || e.fairAt (e.space.ix s)) &&
      p.getD (e.space.ix s) false).map e.space.ix

/-- At the evaluated mask boundary, including exclusion on a miss. -/
theorem findHit_iff {M : Model} {d : Space} {paths : Array (List Val)}
    (r : Reading) (rows : List (String × Rule)) (h : validates M d paths = true)
    (initial : Bool) (p : Array Bool) :
    ((build M r d paths rows).findHit initial true p).isSome = true ↔
    ∃ σ n, Run M r (rows.map Prod.snd) σ ∧ (initial = true → n = 0) ∧
      p.getD (d.ix (σ n)) false = true := by
  obtain ⟨hs, ix, hr⟩ := validates_sound h
  rw [← hit_iff r (rows.map Prod.snd) hs ix hr initial (fun s => p.getD (d.ix s) false = true)]
  have hi (s : Val) : s ∈ initsC M ↔ M.InitC s :=
    ⟨mem_initsC, fun ⟨h₁,h₂⟩ => List.mem_filter.mpr ⟨h₁, beq_iff_eq.mpr h₂⟩⟩
  cases initial <;> simp [findHit, List.find?_isSome, memB_iff, hi, and_assoc, fairAt, build, marks]

def hit (site : String) (initial : Bool) (p : Array Bool) : Json :=
  let present := e.findHit initial false p
  let witness := e.findHit initial true p
  let reason := if witness.isSome then "witnessed" else if !e.live.any id then "no fair run"
    else if present.isSome then "trapped" else if initial then "absent at init" else "unreachable"
  let path := (witness.orElse fun _ => present).map fun i => if initial then [i] else e.trace i
  Json.mkObj [("site", site), ("activation", reason), ("prefix", toJson path)]


/-- Require infinitely many visits to a state predicate, including
visits on implicit stutters. Original helper labels stay unchanged. -/
def recurring (p : Array Bool) : LGraph (Option (Fin e.rules.length)) :=
  { size := e.g.size, deg := e.g.deg, tgt := e.g.tgt, q := e.g.q
    en := fun k => k.elim (fun _ => true) e.g.en
    flag := fun _ _ => false
    hb := fun k => k.elim (fun i _ => p.getD i false) e.g.hb
    hs := fun k => k.elim (fun i => p.getD i false) e.g.hs }

def visits (p q : Array Bool) : Array Bool :=
  avoiding (e.recurring p) (fun k => k.elim false (strength e.rules))
    (none :: e.keys.map some) q

/-- The graph search for a violation is diagnostic. Keep its seed even
if some other branch is trapped. Never promote closure failure to success. -/
def diagnostic (site : String) (bad : Nat → Bool) (hits : List Json) : Json :=
  let found := e.indices.find? bad
  let result := if found.isSome then "fair counterexample"
    else if e.closed then "no counterexample" else "inconclusive"
  Json.mkObj [("site", site), ("triggers", toJson hits), ("search", result),
    ("prefix", toJson (found.map e.trace))]

def notice (site why : String) : Json :=
  Json.mkObj [("site", site), ("reason", why), ("search", "inconclusive")]

/-- Turn a failed occurrence into its own row before combining siblings. -/
private def rowsOrNotice (site : String) : E (List Json) → List Json
  | .ok rs => rs
  | .error msg => [notice site msg]

def trigger (site : String) (ρ : ValEnv) (initial leads : Bool)
    (lhs rhs : TypedTLA.Expr) : E Json := do
  let p ← e.mask ρ lhs
  let triggerRow := e.hit site initial p
  let .ok q := e.mask ρ rhs | return Json.mkObj [("site", site),
    ("triggers", toJson [triggerRow]), ("search", "inconclusive"),
    ("reason", "undefined consequent")]
  let owed := e.g.marks fun i => p.getD i false && !q.getD i false
  let eligible i := !initial || memB (e.space.val i) (initsC e.model)
  let avoid := if leads then e.avoids q else e.live
  return e.diagnostic site (fun i => eligible i && owed.getD i false && avoid.getD i false)
    (if leads then [triggerRow, e.hit (site ++ "/owed") false owed] else [triggerRow])

def rows (e : Evidence) (ρ : ValEnv) (site : String) (φ : Temp) : E (List Json) := do
  match φ with
  | .all x dom child | .any x dom child =>
    let some vs := domOf e.model ρ dom | throw "undefined binder domain"
    if vs.isEmpty then return [notice site "empty domain"]
    return vs.zipIdx.flatMap fun (v,i) =>
      let sub := s!"{site}/{x}[{i}]={reprStr v}"
      rowsOrNotice sub (e.rows (ρ.extend x v) sub child)
  | .and left right =>
    let l := site ++ "/left"
    let r := site ++ "/right"
    return rowsOrNotice l (e.rows ρ l left) ++ rowsOrNotice r (e.rows ρ r right)
  | .leadsTo (.state p) (.state q) => return [← e.trigger site ρ false true p q]
  | .always (.imp (.state p) (.state q)) => return [← e.trigger site ρ false false p q]
  | .imp (.state p) (.state q) => return [← e.trigger site ρ true false p q]
  | .imp (.always (.eventually (.state p))) (.eventually (.state q)) =>
    let a ← e.mask ρ p
    let b ← e.mask ρ q
    let live := e.visits a #[]
    let bad := e.visits a b
    let init i := memB (e.space.val i) (initsC e.model)
    return [e.diagnostic site (fun i => init i && !b.getD i false && bad.getD i false)
      [e.hit site true live]]
  | .eventually (.state q) =>
    let b ← e.mask ρ q
    let bad := e.avoids b
    return [e.diagnostic site (fun i => memB (e.space.val i) (initsC e.model) &&
      !b.getD i false && bad.getD i false) []]
  | .always (.state p) =>
    let a ← e.mask ρ p
    return [e.diagnostic site (fun i => e.fairAt i && !a.getD i false) []]
  | _ => return [notice site "unsupported temporal context"]

def properties (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) : List Json :=
  let refs := ((setting st "properties").map listOf).getD []
  refs.zipIdx.flatMap fun (ref, i) =>
    let path := s!"properties[{i}]@{loc 0 ref}"
    let result : E (List Json) := do
      if let .ok (_, u, key) := refFn st ref then
        let (_, tt) ← trProp st S ref
        e.rows (fun _ => none) s!"{path}/{u}:{key}" tt.φ
      else
        let tt ← trTemp st S 400 (fun _ => none) { st, unit := 0, fn := "property" } ref
        e.rows (fun _ => none) path tt.φ
    rowsOrNotice path result

def report (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) : Json :=
  let missing := e.indices.find? fun i => !e.fairAt i
  Json.mkObj [("closure", toJson (if e.closed then "established" else "inconclusive")),
    ("unextendedPrefix", toJson (missing.map e.trace)), ("good", toJson (e.indices.filter e.fairAt)),
    ("fairness", toJson e.fairnessRows), ("properties", toJson (e.properties st S))]

end Evidence

/-- Scalar and product states can be compared directly to engine fields.
Leave other layouts in the typed evaluator's notation. -/
private def stateJson : Val → Json
  | .int n => toJson n
  | .bool b => toJson b
  | .pair x y => Json.arr #[stateJson x, stateJson y]
  | v => toJson (reprStr v)

/-- No input evidence is trusted. Each invocation checks the selected
graph again and binds rows to the positions in that input. The exit
status concerns initialization and both closure checks only. -/
def check (g : _root_.Surface.Graph) (name : String) (limit : Nat := 4096) :
    E (Json × Bool) := do
  let st ← Pipeline.Surface.Front.run g name
  if stateless st then throw "no transition system"
  unless st.effects.isEmpty do throw "effect fairness not supported"
  -- This diagnostic understands projected conditions. Translate every action
  -- and its view before building the model, then use those rules for both graphs.
  let t ← trModelWith st fun S _ => do
    let (_, rows) ← requests st S
    return rows.map (·.2.1)
  let S := t.S
  let M := t.M
  let (empty, rows) ← requests st S
  let fs := rows.map fun (site, f, view) =>
    (site, { strong := f.strong, action := f.act.a, view : Rule })
  if fs.any (·.2.view.isSome) && !(M.constraints.isEmpty && M.stepConstraints.isEmpty) then
    throw "projected fairness with constraints not supported"
  let (d, paths) ← discover M limit
  if (initsC M).isEmpty then throw "no admitted initial state"
  let t : VTree := Tree.ofList (d.states.mergeSort fun a b => Val.cmp a b != .gt)
  unless checkGlobalC M t do throw "initial conditions not shown"
  for (s,i) in d.states.zipIdx do
    if (M.evA (Model.env s) M.next).2 then throw s!"next evaluation failed at state {i}"
    unless (succs M M.next s).all (fun u => (M.inModel s u).isSome) do
      throw s!"undefined transition constraint at state {i}"
    for (site,a) in fs do
      unless defined M a s do throw s!"fairness evaluation failed at state {i}: {site}"
  let proof := Evidence.build M .constrained d paths fs
  let engine := Evidence.build M .engine d paths fs
  let states := d.states.zipIdx.map fun (s,i) => Json.mkObj
    [("state", stateJson s), ("prefix", toJson (proof.trace i)),
     ("edges", toJson ((succsC M s).map d.ix))]
  let established := proof.closed && engine.closed
  return (Json.mkObj [("model", name), ("stateLimit", toJson limit), ("states", toJson states),
    ("safety", toJson (checkTreeC M t)), ("initial", toJson ((initsC M).map d.ix)),
    ("emptyFairness", toJson empty), ("constrained", proof.report st S),
    ("engine", engine.report st S),
    ("closure", toJson (if established then "established" else "inconclusive"))], established)

def line (g : _root_.Surface.Graph) (name : String) : Json × Bool :=
  match check g name with
  | .ok report => report
  | .error why => (Json.mkObj [("model", name), ("closure", "inconclusive"), ("reason", why)], false)

end Pipeline.Obligations
