/-
Certificates for Spock refinements (F0014 §2): the `LiveOracle` of a Spock model and the spec
it refines, defined by the Lean IR evaluator (`SpockIR.Eval`), and `certify`, one Boolean
check of a certificate file (an `LCert`: per fairness instance a `Q` bit per node and a
lexicographic ranking, weak and strong fairness on both sides), with its soundness theorem
`certify_sound`.

Trust. The specs here are *defined* by the evaluator, whose functions are `partial`, so they
are opaque constants and every theorem below holds of whatever they compute. That they render
Spock's semantics is tested (the walk diff, `spockir.yml`), not proved. `spockcert` runs
`certify` as compiled code; no theorem about a given file is produced. The decoding of the IR
and of the file into a `World` and a `File` is glue outside the theorem: a wrong decoding
yields a true theorem about a different pair of specs.
-/
import SpockIR
import Cert.NodeCert

namespace SpockIR

/-! ### Decidable equality of values

`Val` is a nested inductive, which `deriving DecidableEq` does not handle. Structural
equality is the semantic one because the decoder and the evaluator keep sets and maps in
canonical order (`Val.mkSet`, `Val.put`). -/

mutual
def Val.eqB : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .atom t i, .atom t' i' => t == t' && i == i'
  | .struct t f, .struct t' f' => t == t' && Val.eqBL f f'
  | .ctor t i f, .ctor t' i' f' => t == t' && i == i' && Val.eqBL f f'
  | .tuple f, .tuple f' => Val.eqBL f f'
  | .set f, .set f' => Val.eqBL f f'
  | .seq f, .seq f' => Val.eqBL f f'
  | .map f, .map f' => Val.eqBP f f'
  | _, _ => false
def Val.eqBL : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.eqB a b && Val.eqBL as bs
  | _, _ => false
def Val.eqBP : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (a, x) :: as, (b, y) :: bs => Val.eqB a b && Val.eqB x y && Val.eqBP as bs
  | _, _ => false
end

mutual
theorem Val.eqB_sound : (a b : Val) → Val.eqB a b = true → a = b
  | .bool a, b, h => by cases b <;> simp [Val.eqB] at h; rw [h]
  | .int a, b, h => by cases b <;> simp [Val.eqB] at h; rw [h]
  | .atom t i, b, h => by cases b <;> simp [Val.eqB] at h; rw [h.1, h.2]
  | .struct t f, b, h => by
      cases b with
      | struct t' f' =>
        simp only [Val.eqB, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, Val.eqBL_sound f f' h.2]
      | _ => simp [Val.eqB] at h
  | .ctor t i f, b, h => by
      cases b with
      | ctor t' i' f' =>
        simp only [Val.eqB, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, Val.eqBL_sound f f' h.2]
      | _ => simp [Val.eqB] at h
  | .tuple f, b, h => by
      cases b with
      | tuple f' => simp only [Val.eqB] at h; rw [Val.eqBL_sound f f' h]
      | _ => simp [Val.eqB] at h
  | .set f, b, h => by
      cases b with
      | set f' => simp only [Val.eqB] at h; rw [Val.eqBL_sound f f' h]
      | _ => simp [Val.eqB] at h
  | .seq f, b, h => by
      cases b with
      | seq f' => simp only [Val.eqB] at h; rw [Val.eqBL_sound f f' h]
      | _ => simp [Val.eqB] at h
  | .map f, b, h => by
      cases b with
      | map f' => simp only [Val.eqB] at h; rw [Val.eqBP_sound f f' h]
      | _ => simp [Val.eqB] at h
theorem Val.eqBL_sound : (a b : List Val) → Val.eqBL a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [Val.eqBL, Bool.and_eq_true] at h; rw [Val.eqB_sound a b h.1, Val.eqBL_sound as bs h.2]
  | [], _ :: _, h => by simp [Val.eqBL] at h
  | _ :: _, [], h => by simp [Val.eqBL] at h
theorem Val.eqBP_sound : (a b : List (Val × Val)) → Val.eqBP a b = true → a = b
  | [], [], _ => rfl
  | (a, x) :: as, (b, y) :: bs, h => by
      simp only [Val.eqBP, Bool.and_eq_true] at h
      rw [Val.eqB_sound a b h.1.1, Val.eqB_sound x y h.1.2, Val.eqBP_sound as bs h.2]
  | [], _ :: _, h => by simp [Val.eqBP] at h
  | _ :: _, [], h => by simp [Val.eqBP] at h
end

mutual
theorem Val.eqB_refl : (a : Val) → Val.eqB a a = true
  | .bool a => by simp [Val.eqB]
  | .int a => by simp [Val.eqB]
  | .atom t i => by simp [Val.eqB]
  | .struct t f => by simp only [Val.eqB, Val.eqBL_refl f, Bool.and_true, beq_self_eq_true]
  | .ctor t i f => by simp only [Val.eqB, Val.eqBL_refl f, Bool.and_true, beq_self_eq_true]
  | .tuple f => by simp only [Val.eqB, Val.eqBL_refl f]
  | .set f => by simp only [Val.eqB, Val.eqBL_refl f]
  | .seq f => by simp only [Val.eqB, Val.eqBL_refl f]
  | .map f => by simp only [Val.eqB, Val.eqBP_refl f]
theorem Val.eqBL_refl : (a : List Val) → Val.eqBL a a = true
  | [] => rfl
  | a :: as => by simp only [Val.eqBL, Val.eqB_refl a, Val.eqBL_refl as, Bool.and_self]
theorem Val.eqBP_refl : (a : List (Val × Val)) → Val.eqBP a a = true
  | [] => rfl
  | (a, x) :: as => by simp only [Val.eqBP, Val.eqB_refl a, Val.eqB_refl x, Val.eqBP_refl as, Bool.and_self]
end

instance : DecidableEq Val := fun a b =>
  if h : Val.eqB a b = true then isTrue (Val.eqB_sound a b h)
  else isFalse (fun e => h (e ▸ Val.eqB_refl a))

end SpockIR

namespace SpockCert

open SpockIR LeslieSim

def orElse {α : Type} (m : M α) (d : α) : α :=
  match m with
  | .ok a => a
  | .error _ => d

def okB {α : Type} (m : M α) : Bool :=
  match m with
  | .ok _ => true
  | .error _ => false

/-- Membership by `DecidableEq Val` (`SpockIR` has a non-lawful `BEq Val`, by `cmp`, which
    `List`'s own decidable membership would pick). -/
def memB (x : Val) (l : List Val) : Bool := l.any (fun y => decide (y = x))

theorem memB_iff {x : Val} {l : List Val} : memB x l = true ↔ x ∈ l := by
  simp [memB, List.any_eq_true]

/-- `f(args)`, for a function of the program. -/
def callFn (c : Ctx) (f : FnId) (args : List Val) : M Val := do
  let some fn := c.prog.fns[f]? | throw (.unsupported s!"no function {f}")
  if args.length != fn.params || fn.params > fn.locals.length then
    throw (.unsupported s!"function {f} takes {fn.params} arguments, given {args.length}")
  let env := args.zipIdx.foldl (fun en (v, i) => en.put i v) (Env.new fn.locals.length)
  eval c maxDepth env fn.body

/-- One instance of a fairness condition: the action, its arguments after `self` for one
    combination of the binders, and what a step must change. -/
structure Inst where
  fairness : Nat
  binders : List Val
  action : ActionId
  args : List Val
  changes : Option FnId
  strong : Bool

/-- What the IR determines: the model, the refinement mapping, the spec's actions, and the
    fairness instances of the spec (`ι`) and of the model (`κ`, the helpful actions). -/
structure World where
  c : Ctx
  map : FnId
  init : ActionId
  next : ActionId
  spec : Array Inst
  helpers : Array Inst
  /-- The model has constraints, a symmetry or a view: the engine's graph is not the graph of
      `Ctx.successors`, so `certify` refuses it (F0014 §2). -/
  refused : Bool

namespace World

variable (w : World)

def initsL : List Val := orElse w.c.initStates []
/-- The model's steps, without self-loops: a self-loop is a stutter. -/
def succL (s : Val) : List Val := (orElse (w.c.successors s) []).filter (· ≠ s)
def f (s : Val) : Val := orElse (callFn w.c w.map [s]) default
def absInits : List Val := orElse (runAction w.c maxDepth w.init [] false) []
def absSucc (a : Val) : List Val := orElse (runAction w.c maxDepth w.next [a] false) []
def view (i : Inst) (x : Val) : Val :=
  match i.changes with
  | none => x
  | some ch => orElse (callFn w.c ch [x]) default
def stepsOf (i : Inst) (x : Val) : List Val :=
  orElse (runAction w.c maxDepth i.action (x :: i.args) false) []
/-- `<a>`: a step of the instance's action that changes its view. -/
def angleB (i : Inst) (x y : Val) : Bool :=
  memB y (w.stepsOf i x) && decide (w.view i y ≠ w.view i x)
/-- Enabledness of `<a>`, by full enumeration (not the evaluator's short-circuit). -/
def enabledB (i : Inst) (x : Val) : Bool :=
  (w.stepsOf i x).any (fun y => decide (w.view i y ≠ w.view i x))

theorem enabledB_iff (i : Inst) (x : Val) :
    w.enabledB i x = true ↔ ∃ y, w.angleB i x y = true := by
  simp [enabledB, angleB, List.any_eq_true, memB_iff]

abbrev I := Fin w.spec.size
abbrev K := Fin w.helpers.size

def A (i : w.I) : action Val := fun a b => w.angleB w.spec[i] a b = true
def H (k : w.K) : action Val := fun s s' => w.angleB w.helpers[k] s s' = true
/-- Which helpers are strongly fair. -/
def sf (k : w.K) : Bool := w.helpers[k].strong

/-- The model: its initial states, and its steps. Its fairness is stated in `certify_sound`
    (`H` and `sf`), not as lists here. -/
def concrete : FairSpec Val where
  init := fun s => s ∈ w.initsL
  next := fun s s' => s' ∈ w.succL s

/-- The spec it refines, over the spec's states. -/
def abstract : FairSpec Val where
  init := fun a => a ∈ w.absInits
  next := fun a b => b ∈ w.absSucc a

def oracle : LiveOracle Val Val Val w.I w.K where
  concrete := w.concrete
  abstract := w.abstract
  obs_c := w.f
  obs_a := id
  A := w.A
  inits := w.initsL
  inits_complete := fun _ h => h
  succ := w.succL
  succ_complete := fun _ _ h => h
  initB := fun a => memB a w.absInits
  initB_sound := fun _ h => memB_iff.1 h
  nextB := fun a b => memB b (w.absSucc a)
  nextB_sound := fun _ _ h => memB_iff.1 h
  idx := List.finRange _
  idx_complete := List.mem_finRange
  AB := fun i a b => w.angleB w.spec[i] a b
  AB_sound := fun _ _ _ h => h
  enB := fun i a => w.enabledB w.spec[i] a
  enB_complete := fun _ _ ⟨b, hb⟩ => (w.enabledB_iff _ _).2 ⟨b, hb⟩
  H := w.H
  sf := w.sf
  HB := fun k s s' => w.angleB w.helpers[k] s s'
  HB_complete := fun _ _ _ h => h
  HenB := fun k s => w.enabledB w.helpers[k] s
  HenB_sound := fun _ _ h => (w.enabledB_iff _ _).1 h

end World

/-- A certificate, aligned with a `World` by the loader: edges and initial states by their
    position in the oracle's `succ` and `inits`, fairness data by the World's spec instances.
    An out-of-range index fails the check. -/
structure File where
  st : Array Val
  rep : Array Val
  ini : Array Nat
  tgt : Array (Array Nat)
  seg : Array (Array (List Val))
  /-- Per node, per edge, per spec instance. -/
  wit : Array (Array (Array Nat))
  /-- Per spec instance, per node: the condition `Q`. -/
  q : Array (Array Bool)
  /-- Per spec instance, per node: `[(rank, helper)]`, outermost first; `none` is a level
      with no helper, at a component without `Q`. -/
  levels : Array (Array (List (Nat × Option Nat)))
  depth : Nat

namespace File

def lcert (w : World) (F : File) : LCert Val Val w.I w.K where
  size := F.st.size
  st := fun n => F.st.getD n default
  rep := fun n => F.rep.getD n default
  ini := fun k => F.ini.getD k F.st.size
  tgt := fun n k => (F.tgt.getD n #[]).getD k F.st.size
  seg := fun n k => (F.seg.getD n #[]).getD k []
  wit := fun i n k => ((F.wit.getD n #[]).getD k #[]).getD i.val 0
  q := fun i n => (F.q.getD i.val #[]).getD n false
  strong := fun i => w.spec[i].strong
  depth := F.depth
  -- A helper index out of range reads as a helper level with no helper, `none`, which the
  -- node rule accepts only at a component without `Q`; the check decides.
  lv := fun i n => ((F.levels.getD i.val #[]).getD n []).map fun (r, h) =>
    (r, h.bind fun h => if hh : h < w.helpers.size then some ⟨h, hh⟩ else none)

end File

/-- Whether every evaluator call the check depends on returned a value, at every node: an
    error reads as "no successors" (or `default`) inside the specs, so `certify` requires
    this. The calls: initial states (model and spec), each node's successors, `f`, the spec's
    successors at `f`, each fairness instance's steps at the node (helpers) or its image (spec
    instances), and the `changes` view of the node or image and of every such step. -/
def World.total (w : World) (F : File) : Bool :=
  let c := w.c
  let instOK (i : Inst) (x : Val) : Bool :=
    match runAction c maxDepth i.action (x :: i.args) false with
    | .error _ => false
    | .ok ys =>
      match i.changes with
      | none => true
      | some ch => (x :: ys).all fun y => okB (callFn c ch [y])
  okB c.initStates && okB (runAction c maxDepth w.init [] false) &&
  F.st.all fun s =>
    okB (c.successors s) && okB (callFn c w.map [s]) &&
    okB (runAction c maxDepth w.next [w.f s] false) &&
    w.spec.all (fun i => instOK i (w.f s)) && w.helpers.all (fun i => instOK i s)

/-- The whole check: the `LiveOracle` check of the certificate (graph, segments, `Q` bits,
    and per spec fairness instance the ranking, strong where the instance is strong);
    evaluation total on the certificate's nodes; the model not refused. -/
def certify (w : World) (F : File) : Bool :=
  !w.refused && w.total F && w.oracle.check (F.lcert w)

/-- **Soundness of `certify`.** Every behavior of the model (`Init ∧ □[Next]`) in which each
    of the model's fairness conditions holds, weakly or strongly as the model says, has a
    behavior of the refined spec, with the model's states mapped by `f` equal to the spec's up
    to stuttering, in which each of the spec's fairness conditions holds weakly, and strongly
    where the spec says so. -/
theorem certify_sound (w : World) (F : File) (h : certify w F = true)
    (e : exec Val) (he : w.concrete.toSpec.safety_stutter e)
    (hfair : ∀ k, fairness (w.sf k) (w.H k) e) :
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea) := by
  simp only [certify, Bool.and_eq_true] at h
  exact w.oracle.refines (F.lcert w) h.2 e he hfair

/-- The model's reachable states, by its own `init` and steps. -/
inductive World.Reach (w : World) : Val → Prop
  | init {s : Val} : s ∈ w.initsL → w.Reach s
  | step {s s' : Val} : w.Reach s → s' ∈ w.succL s → w.Reach s'

/-- On a passing check every reachable state of the model is a node of the certificate. -/
theorem reach_node (w : World) (F : File) (h : w.oracle.check (F.lcert w) = true) {s : Val}
    (hs : w.Reach s) : ∃ n, n < F.st.size ∧ F.st.getD n default = s := by
  simp only [LiveOracle.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hini, hnodes⟩, -⟩ := h
  induction hs with
  | @init s hs =>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have := allIdx_get hini k hk
    simp only [LiveOracle.checkInit, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, this.1.1, this.1.2⟩
  | @step s s' _ hs' ih =>
    obtain ⟨n, hn, rfl⟩ := ih
    have := hnodes n hn
    simp only [LiveOracle.checkNode, Bool.and_eq_true] at this
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
    have := allIdx_get this.2 j hj
    simp only [LiveOracle.checkEdge, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, this.1.1.1, this.1.1.2⟩

/-- **What `total` adds.** On a pass, at every reachable state `s` of the model, the evaluator
    returned a value, not an error, for: `s`'s successors, `f s`, the spec's successors at
    `f s`, and the steps of every spec instance at `f s` and every helper at `s`; and the
    model's and the spec's initial states. So the specs `certify_sound` speaks of are the
    evaluator's results, never the empty list or `default` that stands for an error. -/
theorem certify_total (w : World) (F : File) (h : certify w F = true) :
    okB w.c.initStates = true ∧ okB (runAction w.c maxDepth w.init [] false) = true ∧
    ∀ s, w.Reach s →
      okB (w.c.successors s) = true ∧ okB (callFn w.c w.map [s]) = true ∧
      okB (runAction w.c maxDepth w.next [w.f s] false) = true ∧
      (∀ i ∈ w.spec.toList, okB (runAction w.c maxDepth i.action (w.f s :: i.args) false) = true) ∧
      (∀ i ∈ w.helpers.toList, okB (runAction w.c maxDepth i.action (s :: i.args) false) = true) := by
  simp only [certify, Bool.and_eq_true] at h
  obtain ⟨⟨-, ht⟩, hc⟩ := h
  simp only [World.total, Bool.and_eq_true, Array.all_eq_true] at ht
  obtain ⟨⟨hi, hi'⟩, hst⟩ := ht
  refine ⟨hi, hi', fun s hs => ?_⟩
  obtain ⟨n, hn, rfl⟩ := reach_node w F hc hs
  have := hst n hn
  rw [show F.st.getD n default = F.st[n] from by simp [Array.getD, hn]]
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  have inst : ∀ (i : Inst) x, (match runAction w.c maxDepth i.action (x :: i.args) false with
      | .error _ => false
      | .ok ys => match i.changes with
        | none => true
        | some ch => (x :: ys).all fun y => okB (callFn w.c ch [y])) = true →
      okB (runAction w.c maxDepth i.action (x :: i.args) false) = true := by
    intro i x hx
    revert hx; cases runAction w.c maxDepth i.action (x :: i.args) false <;> simp [okB]
  refine ⟨h1, h2, h3, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact inst _ _ (h4 k (by simpa using hk))
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact inst _ _ (h5 k (by simpa using hk))

/-! ### The World of a program

Pure, so that what `certify_sound` is about is a function of the IR: the refinement's mapping
and spec actions, and the fairness instances of the spec and of the model, each condition's
binders enumerated by the evaluator in its domain order. -/

/-- The instances of one fairness condition (`spock_ir::Fairness` JSON). -/
def instancesOf (c : Ctx) (index : Nat) (j : Lean.Json) : Except String (List Inst) := do
  let action ← nat (← field j "action")
  let args ← decodeExprs (← field j "args")
  let binders ← decodeBinders (← field j "binders")
  let locals ← arr (← field j "locals")
  let strong ← bool (← field j "strong")
  let changes ← natOpt j "changes"
  let rows ← (combos c maxDepth (Env.new locals.length) binders fun env => do
      let vs ← args.mapM (eval c maxDepth env)
      let bs := binders.map fun (l, _) => env.getD l default
      return [Val.tuple [Val.tuple bs, Val.tuple vs]]).mapError (fun e => e.msg)
  rows.mapM fun
    | .tuple [.tuple bs, .tuple vs] =>
      pure { fairness := index, binders := bs, action, args := vs, changes, strong }
    | _ => throw "a fairness instance"

def instancesAll (c : Ctx) (j : Lean.Json) : Except String (Array Inst) := do
  let mut out := #[]
  for (fj, k) in (← arr j).zipIdx do
    out := out ++ (← instancesOf c k fj).toArray
  return out

/-- The World of refinement `k` of a program, from the program's JSON. -/
def World.ofProgram (pj : Lean.Json) (k : Nat) : Except String World := do
  let prog ← decodeProgram pj
  let c ← (Ctx.load prog).mapError (fun e => e.msg)
  let mj ← field pj "model"
  let rj ← at_ (← arr (← field mj "refinements")) k
  let m := prog.model
  return {
    c
    map := ← nat (← field rj "map")
    init := ← nat (← field rj "init")
    next := ← nat (← field rj "next")
    spec := ← instancesAll c (← field rj "fairness")
    helpers := ← instancesAll c m.fairness
    refused := !m.constraints.isEmpty || !m.stepConstraints.isEmpty || !m.symmetry.isEmpty ||
      m.view.isSome }

end SpockCert

/-! ### The same check, in chunks

`certifyChunk w F k j` is the part of `certify` for the nodes `n` with `n % k = j` and the
spec instances `i` with `i % k = j`, plus the initial states. `certifyChunk_all`: the `k`
chunks all pass exactly when `certify` passes, so `k` processes (`spockcert --chunk j/k`)
check one certificate, and `certify_sound` holds when every chunk passes. Lean's own tasks
gave no speedup here: sharing the program across threads makes every reference count atomic. -/

namespace SpockCert

open SpockIR LeslieSim

/-- What `total` asks at one node. -/
def World.totalAt (w : World) (s : Val) : Bool :=
  let c := w.c
  let instOK (i : Inst) (x : Val) : Bool :=
    match runAction c maxDepth i.action (x :: i.args) false with
    | .error _ => false
    | .ok ys =>
      match i.changes with
      | none => true
      | some ch => (x :: ys).all fun y => okB (callFn c ch [y])
  okB (c.successors s) && okB (callFn c w.map [s]) &&
    okB (runAction c maxDepth w.next [w.f s] false) &&
    w.spec.all (fun i => instOK i (w.f s)) && w.helpers.all (fun i => instOK i s)

theorem total_eq (w : World) (F : File) : w.total F =
    (okB w.c.initStates && okB (runAction w.c maxDepth w.init [] false) &&
      (List.range F.st.size).all fun n => w.totalAt (F.st.getD n default)) := by
  simp only [World.total, World.totalAt]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [Array.all_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · intro h n hn; simpa [Array.getD, hn] using h n hn
  · intro h n hn; simpa [Array.getD, hn] using h n hn

def certifyChunk (w : World) (F : File) (k j : Nat) : Bool :=
  let o := w.oracle
  let c := F.lcert w
  !w.refused && okB w.c.initStates && okB (runAction w.c maxDepth w.init [] false) &&
  (List.range F.st.size).all (fun n => decide (n % k ≠ j) || w.totalAt (F.st.getD n default)) &&
  allIdx (o.checkInit c) o.inits 0 &&
  (List.range c.size).all (fun n => decide (n % k ≠ j) || o.checkNode c n) &&
  o.idx.all (fun i => decide (i.val % k ≠ j) ||
    (o.graph c i).check o.sf (c.strong i) (c.lv i) c.depth)

/-- `p` at every `n` exactly when, for every `j < k`, at every `n` with `n % k = j`. -/
theorem all_chunks {α : Type} (l : List α) (key : α → Nat) (p : α → Bool) {k : Nat}
    (hk : 0 < k) :
    (∀ j, j < k → l.all (fun a => decide (key a % k ≠ j) || p a) = true) ↔ l.all p = true := by
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h a ha
    rcases h (key a % k) (Nat.mod_lt _ hk) a ha with h1 | h1
    · exact absurd rfl h1
    · exact h1
  · intro h j _ a ha
    exact Or.inr (h a ha)

theorem certifyChunk_all (w : World) (F : File) {k : Nat} (hk : 0 < k) :
    (∀ j, j < k → certifyChunk w F k j = true) ↔ certify w F = true := by
  have e1 := all_chunks (List.range F.st.size) id (fun n => w.totalAt (F.st.getD n default)) hk
  have e2 := all_chunks (List.range (F.lcert w).size) id (w.oracle.checkNode (F.lcert w)) hk
  have e3 := all_chunks w.oracle.idx (fun i => i.val)
    (fun i => (w.oracle.graph (F.lcert w) i).check w.oracle.sf ((F.lcert w).strong i)
      ((F.lcert w).lv i) (F.lcert w).depth) hk
  simp only [id] at e1 e2
  simp only [certifyChunk, certify, total_eq, LiveOracle.check, Bool.and_eq_true]
  constructor
  · intro h
    obtain ⟨⟨⟨⟨⟨⟨hA, hI1⟩, hI2⟩, -⟩, hCI⟩, -⟩, -⟩ := h 0 hk
    exact ⟨⟨hA, ⟨hI1, hI2⟩, e1.1 fun j hj => (h j hj).1.1.1.2⟩,
      ⟨hCI, e2.1 fun j hj => (h j hj).1.2⟩, e3.1 fun j hj => (h j hj).2⟩
  · rintro ⟨⟨hA, ⟨hI1, hI2⟩, hT⟩, ⟨hCI, hN⟩, hG⟩ j hj
    exact ⟨⟨⟨⟨⟨⟨hA, hI1⟩, hI2⟩, e1.2 hT j hj⟩, hCI⟩, e2.2 hN j hj⟩, e3.2 hG j hj⟩

end SpockCert
