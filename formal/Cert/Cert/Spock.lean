/-
Certificates for Spock refinements (F0014 §2): the `LiveOracle` of a Spock model and the spec
it refines, defined by the Lean IR evaluator (`SpockIR.Eval`), and `certify`, one Boolean
check of a certificate file (an `LCert`: per fairness instance a `Q` bit per node and a
lexicographic ranking, weak and strong fairness on both sides), with its soundness theorem
`certify_sound`. `certify` also tests that the model's fairness is machine closed
(Closure.lean), so that the fair behaviors `certify_sound` is about exist and include an
extension of every finite run (`certify_fair_extension`, `certify_nonvacuous`).

Trust. The specs here are defined by the IR evaluator (`SpockIR.Eval`), which is total and
structural: the kernel can run it, so `certify w F = true` for a concrete program and
certificate is a theorem by `decide +kernel` (`Cert.Kernel`), not only a run of `spockcert`.
Actions are programs in Vrai's `Act` (`SpockIR.Den`; equivalently the big-step relation of
`SpockIR.BigStep`), and `certify_sound_act` states the result over `Act.Run`: the model's
behaviors and fairness are those of its actions' programs, the spec's those of the
refinement's. Expressions (the mapping `f`, the views, guards) are evaluated by `evalF`,
which is their definition: deterministic and total, but with no second semantics. Not
proved: that `evalF` and the step rules are Spock's semantics (the walk diff tests it,
`spockir.yml`), and the front end, JSON to `Program`. `spockcert` runs `certify` as compiled
code; a file the kernel checks is the stronger claim, about the `Program` term in that file.
The decoding of the certificate file into a `File` is outside the theorem: a wrong decoding
yields a true theorem about a different certificate, which a pass still makes sound.
-/
import SpockIR
import Cert.Closure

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

theorem okB_iff {α : Type} {m : M α} : okB m = true ↔ ∃ a, m = .ok a := by
  cases m <;> simp [okB]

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
def absInits : List Val := orElse (runAction w.c maxDepth w.init []) []
def absSucc (a : Val) : List Val := orElse (runAction w.c maxDepth w.next [a]) []
def view (i : Inst) (x : Val) : Val :=
  match i.changes with
  | none => x
  | some ch => orElse (callFn w.c ch [x]) default
def stepsOf (i : Inst) (x : Val) : List Val :=
  orElse (runAction w.c maxDepth i.action (x :: i.args)) []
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

/-- The oracle's tests are the specs' definitions, so they are exact. -/
theorem oracle_exact : w.oracle.Exact where
  inits_sound := fun _ h => h
  succ_sound := fun _ _ h => h
  HB_sound := fun _ _ _ h => h
  HenB_complete := fun _ _ ⟨b, hb⟩ => (w.enabledB_iff _ _).2 ⟨b, hb⟩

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
  deriving Repr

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

/-- What `total` asks of a fairness instance at a state `x`: the evaluator answers for the
    instance's steps at `x`, and for the `changes` view of `x` and of every such step. -/
def World.instOK (w : World) (i : Inst) (x : Val) : Bool :=
  match runAction w.c maxDepth i.action (x :: i.args) with
  | .error _ => false
  | .ok ys =>
    match i.changes with
    | none => true
    | some ch => (x :: ys).all fun y => okB (callFn w.c ch [y])

/-- What `total` asks at one node: the node's successors, `f`, the spec's successors at `f`,
    and each fairness instance at the node (helpers) or its image (spec instances). -/
def World.totalAt (w : World) (s : Val) : Bool :=
  okB (w.c.successors s) && okB (callFn w.c w.map [s]) &&
    okB (runAction w.c maxDepth w.next [w.f s]) &&
    w.spec.all (fun i => w.instOK i (w.f s)) && w.helpers.all (fun i => w.instOK i s)

/-- Whether every evaluator call the check depends on returned a value, at every node: an
    error reads as "no successors" (or `default`) inside the specs, so `certify` requires
    this. The calls: initial states (model and spec), and `totalAt` at each node. -/
def World.total (w : World) (F : File) : Bool :=
  okB w.c.initStates && okB (runAction w.c maxDepth w.init []) && F.st.all w.totalAt

/-- The non-vacuity check (`LiveOracle.nonvacuous`, Closure.lean) as part `j` of a split
    check runs it: whole in part `0`, not at all in the others. The machine-closure test is
    one computation over the whole graph, not a conjunction over nodes or helpers. `certify`
    is part `0`. -/
def World.nonvacuousAt (w : World) (F : File) (j : Nat) : Bool :=
  decide (j ≠ 0) || w.oracle.nonvacuous (F.lcert w) (List.finRange _)

theorem World.nonvacuousAt_zero {w : World} {F : File} (h : w.nonvacuousAt F 0 = true) :
    w.oracle.nonvacuous (F.lcert w) (List.finRange _) = true := by
  simpa [World.nonvacuousAt] using h

/-- Where part `j` does not read the certificate's rows for the non-vacuity check: every
    part but part `0`, and every part of a model with no fairness. -/
theorem World.nonvacuousAt_rowfree {w : World} {F : File} {j : Nat}
    (h : j ≠ 0 ∨ w.helpers.size = 0) :
    w.nonvacuousAt F j = (decide (j ≠ 0) || !w.initsL.isEmpty) := by
  rcases h with h | h
  · simp [World.nonvacuousAt, h]
  · have hnil : List.finRange w.helpers.size = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun k _ => absurd k.isLt (by omega)
    simp only [World.nonvacuousAt, LiveOracle.nonvacuous, hnil, LGraph.mcB_nil, Bool.and_true]
    rfl

theorem World.nonvacuousAt_of_zero {w : World} {F : File} (h : w.nonvacuousAt F 0 = true)
    (j : Nat) : w.nonvacuousAt F j = true := by
  simp [World.nonvacuousAt, World.nonvacuousAt_zero h]

/-- The whole check: the `LiveOracle` check of the certificate (graph, segments, `Q` bits,
    and per spec fairness instance the ranking, strong where the instance is strong);
    evaluation total on the certificate's nodes; the model not refused; and the model not
    vacuous: it has an initial state and its fairness is machine closed on the certificate
    graph (`LiveOracle.nonvacuous`, Closure.lean), so that some behavior, and an extension of
    every finite run, satisfies the fairness hypothesis of `certify_sound`
    (`certify_fair_extension`, `certify_nonvacuous`). -/
def certify (w : World) (F : File) : Bool :=
  !w.refused && w.total F && w.oracle.check (F.lcert w) && w.nonvacuousAt F 0

theorem certify_check {w : World} {F : File} (h : certify w F = true) :
    w.oracle.check (F.lcert w) = true := by
  simp only [certify, Bool.and_eq_true] at h
  exact h.1.2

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
  exact w.oracle.refines (F.lcert w) (certify_check h) e he hfair

/-- The model is machine closed: every finite prefix of every behavior of the model
    (`Init ∧ □[Next]`) extends to a behavior in which each of the model's fairness conditions
    holds, the hypothesis of `certify_sound`. -/
def World.MachineClosed (w : World) : Prop :=
  ∀ e₀ : exec Val, w.concrete.toSpec.safety_stutter e₀ → ∀ N : Nat,
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
      ∀ k, fairness (w.sf k) (w.H k) e

/-- Some behavior of the model satisfies the fairness hypothesis of `certify_sound`, and has
    the behavior of the refined spec that `certify_sound` promises. -/
def World.Nonvacuous (w : World) : Prop :=
  ∃ e, w.concrete.toSpec.safety_stutter e ∧ (∀ k, fairness (w.sf k) (w.H k) e) ∧
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧
        (w.spec[i].strong = true → strong_fairness (w.A i) ea)

/-- **Machine closure of the model, on a pass.** Every finite prefix of every behavior of the
    model (`Init ∧ □[Next]`) extends to a behavior in which each of the model's fairness
    conditions holds: the hypothesis of `certify_sound`. So fairness excludes no finite run,
    and `certify_sound` is not vacuous for any of them. -/
theorem certify_fair_extension (w : World) (F : File) (h : certify w F = true) :
    w.MachineClosed := by
  intro e₀ he₀ N
  have hc := certify_check h
  simp only [certify, Bool.and_eq_true] at h
  have hnv := World.nonvacuousAt_zero h.2
  simp only [LiveOracle.nonvacuous, Bool.and_eq_true] at hnv
  exact LiveOracle.fair_extension (LiveOracle.safeOK_of_check _ _ hc) w.oracle_exact
    List.mem_finRange hnv.2 e₀ he₀ N

/-- **A pass is not vacuous.** Some behavior of the model satisfies the fairness hypothesis of
    `certify_sound`, and has the behavior of the refined spec that `certify_sound` promises. -/
theorem certify_nonvacuous (w : World) (F : File) (h : certify w F = true) :
    w.Nonvacuous := by
  have hc := certify_check h
  simp only [certify, Bool.and_eq_true] at h
  exact LiveOracle.refines_nonvacuous hc w.oracle_exact List.mem_finRange
    (World.nonvacuousAt_zero h.2)

/-- **The machine-closure test is exact for the model.** On a certificate whose `LiveOracle`
    check passes and whose nodes are all reachable from its initial nodes, the test passes
    iff the model's fairness is machine closed:
    every finite prefix of every behavior of the model extends to a behavior in which each of
    the model's fairness conditions holds. A failure of the test is a finite run of the model
    with no fair extension, never an artefact of the graph. `certify_closure_iff_reachable`
    is the form with the reachability hypothesis replaced by a test. -/
theorem certify_closure_iff (w : World) (F : File) (hc : w.oracle.check (F.lcert w) = true)
    (hreach : ∀ n, n < (F.lcert w).size → (w.oracle.fgraph (F.lcert w)).Reach
      (fun n => ∃ k, k < w.initsL.length ∧ n = (F.lcert w).ini k) n) :
    (w.oracle.fgraph (F.lcert w)).mcB w.sf (List.finRange _) = true ↔
      ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (w.sf k) (w.H k) e :=
  LiveOracle.fair_extension_iff (LiveOracle.safeOK_of_check _ _ hc) w.oracle_exact
    List.mem_finRange hreach

/-- **The machine-closure test is exact for the model, on a certificate that passes the
    reachability test** (`LiveOracle.reachable`: forward passes from the initial nodes mark every
    node). Both hypotheses are Boolean tests of the certificate. `spockcert` says "not
    machine closed" exactly when both pass and the machine-closure test fails
    (`certify_not_closed`). -/
theorem certify_closure_iff_reachable (w : World) (F : File)
    (hc : w.oracle.check (F.lcert w) = true) (hr : w.oracle.reachable (F.lcert w) = true) :
    (w.oracle.fgraph (F.lcert w)).mcB w.sf (List.finRange _) = true ↔
      ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (w.sf k) (w.H k) e :=
  certify_closure_iff w F hc (LiveOracle.reach_of_reachable hr)

/-- **What `spockcert`'s "not machine closed" means.** The `LiveOracle` check and the
    reachability test pass and the machine-closure test fails: then some finite run of the
    model has no extension in which each of the model's fairness conditions holds. -/
theorem certify_not_closed (w : World) (F : File) (hc : w.oracle.check (F.lcert w) = true)
    (hr : w.oracle.reachable (F.lcert w) = true)
    (hmc : (w.oracle.fgraph (F.lcert w)).mcB w.sf (List.finRange _) = false) :
    ¬ ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
      ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
        ∀ k, fairness (w.sf k) (w.H k) e := fun h => by
  rw [(certify_closure_iff_reachable w F hc hr).mpr h] at hmc
  cases hmc

/-- **The reachability test is exact for the certificate.** On a certificate whose
    `LiveOracle` check passes, the test passes iff every certificate node is reachable from
    an initial node. So a certificate that fails it has a node that no run of the graph from
    the initial nodes visits (`certify_unreachable_node`). -/
theorem certify_reachable_iff (w : World) (F : File) (hc : w.oracle.check (F.lcert w) = true) :
    w.oracle.reachable (F.lcert w) = true ↔
      ∀ n, n < (F.lcert w).size → (w.oracle.fgraph (F.lcert w)).Reach
        (fun n => ∃ k, k < w.initsL.length ∧ n = (F.lcert w).ini k) n :=
  LiveOracle.reachable_iff (LiveOracle.safeOK_of_check _ _ hc)

/-- **What `spockcert`'s "some certificate node is not reachable" means.** The
    `LiveOracle` check passes and the reachability test fails: then some certificate node is
    not reachable from the certificate's initial nodes. -/
theorem certify_unreachable_node (w : World) (F : File)
    (hc : w.oracle.check (F.lcert w) = true) (hr : w.oracle.reachable (F.lcert w) = false) :
    ∃ n, n < (F.lcert w).size ∧ ¬ (w.oracle.fgraph (F.lcert w)).Reach
      (fun n => ∃ k, k < w.initsL.length ∧ n = (F.lcert w).ini k) n :=
  Classical.byContradiction fun h => by
    rw [(certify_reachable_iff w F hc).mpr fun n hn =>
      Classical.byContradiction fun hn' => h ⟨n, hn, hn'⟩] at hr
    cases hr

/-- **`spockcert`'s "not machine closed", as an equivalence: a corollary.** This is
    `LiveOracle.not_closed_iff` on the model's oracle, which is `fair_extension_iff` negated:
    under `hreach` (every certificate node is reachable from the initial nodes) the
    reachability test passes (`certify_reachable_iff`) and what is left is the
    machine-closure test. `certify_not_closed` is the forward direction without `hreach`;
    when the reachability test fails, `certify_unreachable_node` says what that means, and
    the CLI reports it. -/
theorem certify_not_closed_iff (w : World) (F : File) (hc : w.oracle.check (F.lcert w) = true)
    (hreach : ∀ n, n < (F.lcert w).size → (w.oracle.fgraph (F.lcert w)).Reach
      (fun n => ∃ k, k < w.initsL.length ∧ n = (F.lcert w).ini k) n) :
    (w.oracle.reachable (F.lcert w) &&
        !(w.oracle.fgraph (F.lcert w)).mcB w.sf (List.finRange _)) = true ↔
      ¬ ∀ e₀, w.concrete.toSpec.safety_stutter e₀ → ∀ N,
        ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
          ∀ k, fairness (w.sf k) (w.H k) e :=
  LiveOracle.not_closed_iff (LiveOracle.safeOK_of_check _ _ hc) w.oracle_exact
    List.mem_finRange hreach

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

/-- At a state, every evaluator call the specs depend on returned a value: the state's
    successors, `f`, the spec's successors at the image, and the steps of every spec instance
    at the image and of every helper at the state. -/
def World.OkAt (w : World) (s : Val) : Prop :=
  okB (w.c.successors s) = true ∧ okB (callFn w.c w.map [s]) = true ∧
  okB (runAction w.c maxDepth w.next [w.f s]) = true ∧
  (∀ i ∈ w.spec.toList, okB (runAction w.c maxDepth i.action (w.f s :: i.args)) = true) ∧
  (∀ i ∈ w.helpers.toList, okB (runAction w.c maxDepth i.action (s :: i.args)) = true)

/-- The evaluator returned a value, not an error, for the model's and the spec's initial
    states and at every reachable state of the model (`OkAt`). So the specs `certify_sound`
    speaks of are the evaluator's results, never the empty list or `default` that stands for
    an error. The conclusion of `certify_total`, `certifyQ_total` and `certifyQS_total`. -/
def World.Total (w : World) : Prop :=
  okB w.c.initStates = true ∧ okB (runAction w.c maxDepth w.init []) = true ∧
    ∀ s, w.Reach s → w.OkAt s

theorem World.instOK_ok {w : World} {i : Inst} {x : Val} (h : w.instOK i x = true) :
    okB (runAction w.c maxDepth i.action (x :: i.args)) = true := by
  unfold World.instOK at h
  revert h; cases runAction w.c maxDepth i.action (x :: i.args) <;> simp [okB]

theorem World.okAt_of_totalAt {w : World} {s : Val} (h : w.totalAt s = true) : w.OkAt s := by
  simp only [World.totalAt, Bool.and_eq_true, Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact World.instOK_ok (h4 k (by simpa using hk))
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact World.instOK_ok (h5 k (by simpa using hk))

/-- `Total` from `total` of a file whose states include every reachable state. -/
theorem World.total_of_nodes {w : World} {F : File} (ht : w.total F = true)
    (hr : ∀ s, w.Reach s → s ∈ F.st.toList) : w.Total := by
  simp only [World.total, Bool.and_eq_true, Array.all_eq_true] at ht
  refine ⟨ht.1.1, ht.1.2, fun s hs => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (hr s hs)
  exact World.okAt_of_totalAt (ht.2 n (by simpa using hn))

/-- **What `total` adds.** On a pass, at every reachable state `s` of the model, the evaluator
    returned a value, not an error (`World.Total`). -/
theorem certify_total (w : World) (F : File) (h : certify w F = true) : w.Total := by
  have hc := certify_check h
  simp only [certify, Bool.and_eq_true] at h
  refine World.total_of_nodes h.1.1.2 fun s hs => ?_
  obtain ⟨n, hn, rfl⟩ := reach_node w F hc hs
  rw [show F.st.getD n default = F.st[n] from by simp [Array.getD, hn]]
  exact Array.getElem_mem_toList hn

/-! ### The World of a program

Pure, so that what `certify_sound` is about is a function of the IR: the refinement's mapping
and spec actions, and the fairness instances of the spec and of the model, each condition's
binders enumerated by the evaluator in its domain order. -/

/-- The instances of one fairness condition. -/
def instancesOf (c : Ctx) (index : Nat) (fa : Fairness) : Except String (List Inst) := do
  let rows ← (combos c maxDepth (Env.new fa.locals) fa.binders fun env => do
      let vs ← fa.args.mapM (eval c maxDepth env)
      let bs := fa.binders.map fun (l, _) => env.getD l default
      return [Val.tuple [Val.tuple bs, Val.tuple vs]]).mapError (fun e => e.msg)
  rows.mapM fun
    | .tuple [.tuple bs, .tuple vs] =>
      pure { fairness := index, binders := bs, action := fa.action, args := vs,
             changes := fa.changes, strong := fa.strong }
    | _ => throw "a fairness instance"

def instancesAll (c : Ctx) (fs : List Fairness) : Except String (Array Inst) := do
  let mut out := #[]
  for (fa, k) in fs.zipIdx do
    out := out ++ (← instancesOf c k fa).toArray
  return out

/-- The World of refinement `k` of a program. Pure and total, so the kernel can build it. -/
def World.ofIR (prog : Program) (k : Nat) : Except String World := do
  let c ← (Ctx.load prog).mapError (fun e => e.msg)
  let some r := prog.model.refinements[k]? | throw s!"no refinement {k}"
  let m := prog.model
  return {
    c
    map := r.map
    init := r.init
    next := r.next
    spec := ← instancesAll c r.fairness
    helpers := ← instancesAll c m.fair
    refused := !m.constraints.isEmpty || !m.stepConstraints.isEmpty || !m.symmetry.isEmpty ||
      m.view.isSome }

/-- The World of refinement `k` of a program, from the program's JSON: decode it, and check
that every fairness condition decoded (`decodeModel` drops conditions it can't read). -/
def World.ofProgram (pj : Lean.Json) (k : Nat) : Except String World := do
  let prog ← decodeProgram pj
  let raw ← arr (← field (← field pj "model") "fairness")
  if raw.length != prog.model.fair.length then throw "a fairness condition that doesn't decode"
  World.ofIR prog k

theorem total_eq (w : World) (F : File) : w.total F =
    (okB w.c.initStates && okB (runAction w.c maxDepth w.init []) &&
      (List.range F.st.size).all fun n => w.totalAt (F.st.getD n default)) := by
  simp only [World.total]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [Array.all_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · intro h n hn; simpa [Array.getD, hn] using h n hn
  · intro h n hn; simpa [Array.getD, hn] using h n hn

/-- Chunk `j` of `k` of `certify`: the per-node checks at the nodes `n % k = j`, the graph
    check of the spec fairness instances `i % k = j`, and in chunk `0` the non-vacuity check.
    All `k` chunks pass exactly when `certify` does (`certifyChunk_all`). -/
def certifyChunk (w : World) (F : File) (k j : Nat) : Bool :=
  let o := w.oracle
  let c := F.lcert w
  !w.refused && okB w.c.initStates && okB (runAction w.c maxDepth w.init []) &&
  (List.range F.st.size).all (fun n => decide (n % k ≠ j) || w.totalAt (F.st.getD n default)) &&
  allIdx (o.checkInit c) o.inits 0 &&
  (List.range c.size).all (fun n => decide (n % k ≠ j) || o.checkNode c n) &&
  o.idx.all (fun i => decide (i.val % k ≠ j) ||
    (o.graph c i).check o.sf (c.strong i) (c.lv i) c.depth) &&
  w.nonvacuousAt F j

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
    obtain ⟨⟨⟨⟨⟨⟨⟨hA, hI1⟩, hI2⟩, -⟩, hCI⟩, -⟩, -⟩, hNV⟩ := h 0 hk
    exact ⟨⟨⟨hA, ⟨hI1, hI2⟩, e1.1 fun j hj => (h j hj).1.1.1.1.2⟩,
      ⟨hCI, e2.1 fun j hj => (h j hj).1.1.2⟩, e3.1 fun j hj => (h j hj).1.2⟩, hNV⟩
  · rintro ⟨⟨⟨hA, ⟨hI1, hI2⟩, hT⟩, ⟨hCI, hN⟩, hG⟩, hNV⟩ j hj
    exact ⟨⟨⟨⟨⟨⟨⟨hA, hI1⟩, hI2⟩, e1.2 hT j hj⟩, hCI⟩, e2.2 hN j hj⟩, e3.2 hG j hj⟩,
      World.nonvacuousAt_of_zero hNV j⟩

/-! ### The theorem over `Act.Run`

`certify_sound` speaks of the evaluator's lists. Here the model and the spec are their
programs in `Act` (`SpockIR.Den`): an initial state is a good run of the `init` action's
program, a step a good run of `next`'s program from the state. The evaluator only links the
two, by `runAction_ok`. -/

namespace World

variable (w : World)

/-- `s` is an initial state of the model: a run of its `init` program ends in `s`. -/
def RunInit (s : Val) : Prop :=
  (actionProg w.c maxDepth w.c.prog.model.init []).Run default (.ok () s)
/-- A step of the model: a run of its `next` program from `s` ends in `s' ≠ s`. -/
def RunNext (s s' : Val) : Prop :=
  s' ≠ s ∧ (actionProg w.c maxDepth w.c.prog.model.next [s]).Run default (.ok () s')
/-- The model's behaviors, `Init ∧ □[Next]`, over `Act.Run`. -/
def RunBehavior (e : exec Val) : Prop :=
  w.RunInit (e 0) ∧ ∀ t, w.RunNext (e t) (e (t + 1)) ∨ e t = e (t + 1)
/-- The spec's initial states: runs of the refinement's `init` program. -/
def AbsInit (a : Val) : Prop := (actionProg w.c maxDepth w.init []).Run default (.ok () a)
/-- The spec's steps: runs of the refinement's `next` program from `a`. -/
def AbsNext (a b : Val) : Prop := (actionProg w.c maxDepth w.next [a]).Run default (.ok () b)
/-- The spec's behaviors, `Init ∧ □[Next]`, over `Act.Run`. -/
def AbsBehavior (ea : exec Val) : Prop :=
  w.AbsInit (ea 0) ∧ ∀ t, w.AbsNext (ea t) (ea (t + 1)) ∨ ea t = ea (t + 1)

end World

theorem ok_of_okB {α : Type} {m : M α} (h : okB m = true) : ∃ a, m = .ok a := by
  cases m with
  | ok a => exact ⟨a, rfl⟩
  | error _ => simp [okB] at h

/-- What the evaluator lists, the action's program runs to, whether or not it is total. -/
theorem run_of_mem_orElse {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val} {s : Val}
    (h : s ∈ orElse (runAction c fuel a args) []) :
    (actionProg c fuel a args).Run default (.ok () s) := by
  cases hr : runAction c fuel a args with
  | ok l => rw [hr] at h; exact ((runAction_ok hr).2.2 s).1 h
  | error _ => rw [hr] at h; simp [orElse] at h

/-- Where the evaluator returned a value, it lists every good run of the action's program. -/
theorem mem_orElse_of_run {c : Ctx} {fuel : Nat} {a : ActionId} {args : List Val} {s : Val}
    (hok : okB (runAction c fuel a args) = true)
    (h : (actionProg c fuel a args).Run default (.ok () s)) :
    s ∈ orElse (runAction c fuel a args) [] := by
  obtain ⟨l, hl⟩ := ok_of_okB hok
  rw [hl]; exact ((runAction_ok hl).2.2 s).2 h

/-- On a passing check, every `Act` behavior of the model is a behavior of `w.concrete`. -/
theorem concrete_of_run (w : World) (F : File) (h : certify w F = true) (e : exec Val)
    (he : w.RunBehavior e) : w.concrete.toSpec.safety_stutter e := by
  obtain ⟨hi, -, hreach⟩ := certify_total w F h
  have hstep : ∀ t, w.Reach (e t) → (e (t + 1) ∈ w.succL (e t) ∨ e t = e (t + 1)) := by
    intro t hr
    rcases he.2 t with ⟨hne, hrun⟩ | heq
    · left
      simp only [World.succL, List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_orElse_of_run (hreach _ hr).1 hrun, hne⟩
    · exact Or.inr heq
  have hr : ∀ t, w.Reach (e t) := by
    intro t
    induction t with
    | zero => exact .init (mem_orElse_of_run hi he.1)
    | succ t ih =>
      rcases hstep t ih with h1 | h1
      · exact .step ih h1
      · rw [← h1]; exact ih
  refine ⟨mem_orElse_of_run hi he.1, always_action_iff.2 fun t => hstep t (hr t)⟩

/-- Every behavior of `w.abstract` is an `Act` behavior of the spec. -/
theorem run_of_abstract (w : World) (ea : exec Val)
    (h : w.abstract.toSpec.safety_stutter ea) : w.AbsBehavior ea := by
  obtain ⟨h0, hs⟩ := h
  refine ⟨run_of_mem_orElse h0, fun t => ?_⟩
  rcases always_action_iff.1 hs t with h1 | h1
  · exact Or.inl (run_of_mem_orElse h1)
  · exact Or.inr h1

/-- **Soundness of `certify`, over `Act.Run`.** On a pass, every behavior of the model's
`Act` programs in which each of the model's fairness conditions holds has a behavior of the
spec's `Act` programs, with the model's states mapped by `f` equal to the spec's up to
stuttering, in which each of the spec's fairness conditions holds. -/
theorem certify_sound_run (w : World) (F : File) (h : certify w F = true)
    (e : exec Val) (he : w.RunBehavior e) (hfair : ∀ k, fairness (w.sf k) (w.H k) e) :
    ∃ ea, w.AbsBehavior ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea) := by
  obtain ⟨ea, hs, hx, hf⟩ := certify_sound w F h e (concrete_of_run w F h e he) hfair
  exact ⟨ea, run_of_abstract w ea hs, hx, hf⟩

/-- The model's fairness actions, over `Act.Run`: at a reachable state, on a pass, a step of
helper `k` is a run of its action's program that changes the helper's view. -/
theorem H_iff_run (w : World) (F : File) (h : certify w F = true) (k : w.K) {s : Val}
    (hs : w.Reach s) (s' : Val) :
    w.H k s s' ↔
      (actionProg w.c maxDepth w.helpers[k].action (s :: w.helpers[k].args)).Run default
        (.ok () s') ∧ w.view w.helpers[k] s' ≠ w.view w.helpers[k] s := by
  obtain ⟨-, -, hreach⟩ := certify_total w F h
  have hok := (hreach s hs).2.2.2.2 w.helpers[k] (by simp)
  simp only [World.H, World.angleB, Bool.and_eq_true, memB_iff, decide_eq_true_eq,
    World.stepsOf]
  exact ⟨fun ⟨h1, h2⟩ => ⟨run_of_mem_orElse h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨mem_orElse_of_run hok h1, h2⟩⟩

/-- The spec's fairness actions, over `Act.Run`, at the image of a reachable state. -/
theorem A_iff_run (w : World) (F : File) (h : certify w F = true) (i : w.I) {s : Val}
    (hs : w.Reach s) (b : Val) :
    w.A i (w.f s) b ↔
      (actionProg w.c maxDepth w.spec[i].action (w.f s :: w.spec[i].args)).Run default
        (.ok () b) ∧ w.view w.spec[i] b ≠ w.view w.spec[i] (w.f s) := by
  obtain ⟨-, -, hreach⟩ := certify_total w F h
  have hok := (hreach s hs).2.2.2.1 w.spec[i] (by simp)
  simp only [World.A, World.angleB, Bool.and_eq_true, memB_iff, decide_eq_true_eq,
    World.stepsOf]
  exact ⟨fun ⟨h1, h2⟩ => ⟨run_of_mem_orElse h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨mem_orElse_of_run hok h1, h2⟩⟩

/-! ### Fairness over `Act.Run` too -/

namespace World

variable (w : World)

/-- A step of helper `k` over `Act.Run`: a run of its action's program that changes the
helper's view. -/
def HRun (k : w.K) : action Val := fun s s' =>
  (actionProg w.c maxDepth w.helpers[k].action (s :: w.helpers[k].args)).Run default (.ok () s') ∧
    w.view w.helpers[k] s' ≠ w.view w.helpers[k] s

/-- A step of spec instance `i` over `Act.Run`. -/
def ARun (i : w.I) : action Val := fun a b =>
  (actionProg w.c maxDepth w.spec[i].action (a :: w.spec[i].args)).Run default (.ok () b) ∧
    w.view w.spec[i] b ≠ w.view w.spec[i] a

end World

theorem wf_congr {a b : action Val} {e : exec Val} (h : ∀ t s', a (e t) s' ↔ b (e t) s') :
    weak_fairness a e ↔ weak_fairness b e := by
  simp only [weak_fairness, always, tla_implies, tla_enabled, state_pred, enabled, eventually,
    action_pred, exec.drop, h]

theorem sf_congr {a b : action Val} {e : exec Val} (h : ∀ t s', a (e t) s' ↔ b (e t) s') :
    strong_fairness a e ↔ strong_fairness b e := by
  simp only [strong_fairness, always, tla_implies, tla_enabled, state_pred, enabled, eventually,
    action_pred, exec.drop, h]

theorem fairness_congr {a b : action Val} {e : exec Val} (st : Bool)
    (h : ∀ t s', a (e t) s' ↔ b (e t) s') : fairness st a e ↔ fairness st b e := by
  cases st
  · exact wf_congr h
  · exact sf_congr h

/-- On a passing check, every state of an `Act` behavior of the model is reachable. -/
theorem reach_of_run (w : World) (F : File) (h : certify w F = true) {e : exec Val}
    (he : w.RunBehavior e) (t : Nat) : w.Reach (e t) := by
  obtain ⟨hi, -, hreach⟩ := certify_total w F h
  induction t with
  | zero => exact .init (mem_orElse_of_run hi he.1)
  | succ t ih =>
    rcases he.2 t with ⟨hne, hrun⟩ | heq
    · refine .step ih ?_
      simp only [World.succL, List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_orElse_of_run (hreach _ ih).1 hrun, hne⟩
    · rw [← heq]; exact ih

/-- Every position of a stutter expansion of `x` holds a value of `x`. -/
theorem stutterExpands_mem {O : Type} {g : Nat → Nat} {y x : Nat → O}
    (h : StutterExpands g y x) (n : Nat) : ∃ k, y n = x k := by
  obtain ⟨h0, hinc, -, hmid⟩ := h
  have : ∃ k, g k ≤ n ∧ n < g (k + 1) := by
    induction n with
    | zero => exact ⟨0, by rw [h0]; exact Nat.le_refl 0, by have := hinc 0; omega⟩
    | succ n ih =>
      obtain ⟨k, h1, h2⟩ := ih
      by_cases h3 : n + 1 < g (k + 1)
      · exact ⟨k, by omega, h3⟩
      · exact ⟨k + 1, by omega, by have := hinc (k + 1); omega⟩
  obtain ⟨k, h1, h2⟩ := this
  rcases (hmid k n h1 h2).1 with h | h
  · exact ⟨k, h⟩
  · exact ⟨k + 1, h⟩

/-- **Soundness of `certify`, wholly over `Act.Run`.** As `certify_sound_run`, with the
fairness of the model and of the spec also stated over runs of their actions' programs
(`HRun`, `ARun`). What remains a function of the evaluator is expressions: `f`, the views,
and the fairness instances (their binders' domains and arguments, `instancesOf`), which are
deterministic and total by definition. -/
theorem certify_sound_act (w : World) (F : File) (h : certify w F = true)
    (e : exec Val) (he : w.RunBehavior e) (hfair : ∀ k, fairness (w.sf k) (w.HRun k) e) :
    ∃ ea, w.AbsBehavior ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.ARun i) ea ∧
        (w.spec[i].strong = true → strong_fairness (w.ARun i) ea) := by
  have hr := reach_of_run w F h he
  have hH : ∀ k, fairness (w.sf k) (w.H k) e := fun k =>
    (fairness_congr _ fun t s' => H_iff_run w F h k (hr t) s').2 (hfair k)
  obtain ⟨ea, hs, ⟨g, hx⟩, hf⟩ := certify_sound_run w F h e he hH
  have hA : ∀ i t b, w.A i (ea t) b ↔ w.ARun i (ea t) b := fun i t b => by
    obtain ⟨k, hk⟩ := stutterExpands_mem hx t
    have hk' : ea t = w.f (e k) := hk
    rw [hk']
    exact A_iff_run w F h i (hr k) b
  exact ⟨ea, hs, ⟨g, hx⟩, fun i => ⟨(wf_congr (hA i)).1 (hf i).1,
    fun hst => (sf_congr (hA i)).1 ((hf i).2 hst)⟩⟩

/-- Every behavior of `w.concrete` is an `Act` behavior of the model. -/
theorem run_of_concrete (w : World) (e : exec Val)
    (h : w.concrete.toSpec.safety_stutter e) : w.RunBehavior e := by
  obtain ⟨h0, hs⟩ := h
  refine ⟨run_of_mem_orElse h0, fun t => ?_⟩
  rcases always_action_iff.1 hs t with h1 | h1
  · have h1 : e (t + 1) ∈ w.succL (e t) := h1
    simp only [World.succL, List.mem_filter, decide_eq_true_eq] at h1
    exact Or.inl ⟨h1.2, run_of_mem_orElse h1.1⟩
  · exact Or.inr h1

/-- **Machine closure of the model, over `Act.Run`.** On a pass, every finite prefix of every
`Act` behavior of the model extends to an `Act` behavior in which each of the model's fairness
conditions holds over runs of its action's program: the hypothesis of `certify_sound_act`. -/
theorem certify_fair_extension_act (w : World) (F : File) (h : certify w F = true)
    (e₀ : exec Val) (he₀ : w.RunBehavior e₀) (N : Nat) :
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.RunBehavior e ∧
      ∀ k, fairness (w.sf k) (w.HRun k) e := by
  obtain ⟨e, hpre, he, hf⟩ :=
    certify_fair_extension w F h e₀ (concrete_of_run w F h e₀ he₀) N
  have hrun := run_of_concrete w e he
  exact ⟨e, hpre, hrun, fun k =>
    (fairness_congr _ fun t s' => H_iff_run w F h k (reach_of_run w F h hrun t) s').1 (hf k)⟩

/-- **A pass is not vacuous, over `Act.Run`.** Some `Act` behavior of the model satisfies the
fairness hypothesis of `certify_sound_act`. -/
theorem certify_exists_fair_act (w : World) (F : File) (h : certify w F = true) :
    ∃ e, w.RunBehavior e ∧ ∀ k, fairness (w.sf k) (w.HRun k) e := by
  obtain ⟨e, he, hf, -⟩ := certify_nonvacuous w F h
  have hrun := run_of_concrete w e he
  exact ⟨e, hrun, fun k =>
    (fairness_congr _ fun t s' => H_iff_run w F h k (reach_of_run w F h hrun t) s').1 (hf k)⟩

/-- **The non-vacuous refinement, over `Act.Run`.** On a pass there is a fair `Act` behavior
of the model together with the behavior of the spec that `certify_sound_act` gives it. -/
theorem certify_nonvacuous_act (w : World) (F : File) (h : certify w F = true) :
    ∃ e, w.RunBehavior e ∧ (∀ k, fairness (w.sf k) (w.HRun k) e) ∧
      ∃ ea, w.AbsBehavior ea ∧
        (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
        ∀ i, weak_fairness (w.ARun i) ea ∧
          (w.spec[i].strong = true → strong_fairness (w.ARun i) ea) := by
  obtain ⟨e, he, hf⟩ := certify_exists_fair_act w F h
  exact ⟨e, he, hf, certify_sound_act w F h e he hf⟩

/-! ### A check of a program, for the kernel -/

/-- Build refinement `k`'s World from a program and check a certificate against it. -/
def certifyIR (prog : Program) (k : Nat) (F : File) : Bool :=
  match World.ofIR prog k with
  | .ok w => certify w F
  | .error _ => false

/-- What a pass of `certifyIR` proves, for the program's World: `certify_sound_act` (every
fair behavior of the model refines the spec); `certify_fair_extension_act` (every finite
prefix of a behavior of the model extends to a fair behavior, so the fairness hypothesis
excludes no finite run); and `certify_exists_fair_act` (a fair behavior exists, so the first
part is about at least one). A file that proves `certifyIR prog k F = true` by `decide +kernel`
makes this a kernel-checked theorem about `prog`. -/
theorem certifyIR_sound {prog : Program} {k : Nat} {F : File} (h : certifyIR prog k F = true) :
    ∃ w, World.ofIR prog k = .ok w ∧
      (∀ e, w.RunBehavior e → (∀ k, fairness (w.sf k) (w.HRun k) e) →
        ∃ ea, w.AbsBehavior ea ∧
          (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
          ∀ i, weak_fairness (w.ARun i) ea ∧
            (w.spec[i].strong = true → strong_fairness (w.ARun i) ea)) ∧
      (∀ e₀, w.RunBehavior e₀ → ∀ N, ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.RunBehavior e ∧
        ∀ k, fairness (w.sf k) (w.HRun k) e) ∧
      ∃ e, w.RunBehavior e ∧ ∀ k, fairness (w.sf k) (w.HRun k) e := by
  unfold certifyIR at h
  split at h
  · next w hw =>
    exact ⟨w, hw, fun e he hf => certify_sound_act w F h e he hf,
      fun e₀ he₀ N => certify_fair_extension_act w F h e₀ he₀ N, certify_exists_fair_act w F h⟩
  · simp at h

/-- Part `j` of `n` of every check of `certify` that is per node, at the nodes `≡ j (mod n)`,
including each fairness instance's graph check (`certifyChunk` splits that by instance only).
The non-vacuity test is not per node and not here (`certifyPart`, and SubAction.lean). -/
def World.certifyPartRest (w : World) (F : File) (n j : Nat) : Bool :=
  let o := w.oracle
  let c := F.lcert w
  !w.refused && okB w.c.initStates && okB (runAction w.c maxDepth w.init []) &&
  allIdx (o.checkInit c) o.inits 0 &&
  (List.range F.st.size).all (fun m => decide (m % n ≠ j) || w.totalAt (F.st.getD m default)) &&
  (List.range c.size).all (fun m => decide (m % n ≠ j) || o.checkNode c m) &&
  o.idx.all (fun i =>
    let G := o.graph c i
    (List.range G.size).all fun m => decide (m % n ≠ j) ||
      (G.nodeOK o.sf (c.strong i) (c.lv i) c.depth m &&
        (List.range (G.deg m)).all (G.edgeOK (c.strong i) (c.lv i) m)))

/-- Part `j` of `n` of `certify`: `certifyPartRest`, and the non-vacuity check in part `0`.
For the kernel: `n` parts are `n` declarations, each with work and memory a share of the whole,
but for part `0`, which runs the machine-closure test on the whole graph. -/
def certifyPart (w : World) (F : File) (n j : Nat) : Bool :=
  w.certifyPartRest F n j && w.nonvacuousAt F j

/-- The parts of `certifyPartRest` give all of `certify` but the non-vacuity test. -/
theorem rest_of_parts (w : World) (F : File) {n : Nat} (hn : 0 < n)
    (h : ∀ j, j < n → w.certifyPartRest F n j = true) :
    (!w.refused && w.total F && w.oracle.check (F.lcert w)) = true := by
  simp only [World.certifyPartRest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hA, hI1⟩, hI2⟩, hCI⟩, -⟩, -⟩, -⟩ := h 0 hn
  have e1 := (all_chunks (List.range F.st.size) id
    (fun m => w.totalAt (F.st.getD m default)) hn).1 fun j hj => (h j hj).1.1.2
  have e2 := (all_chunks (List.range (F.lcert w).size) id
    (w.oracle.checkNode (F.lcert w)) hn).1 fun j hj => (h j hj).1.2
  have e3 : w.oracle.idx.all (fun i => (w.oracle.graph (F.lcert w) i).check w.oracle.sf
      ((F.lcert w).strong i) ((F.lcert w).lv i) (F.lcert w).depth) = true := by
    simp only [List.all_eq_true] at h ⊢
    intro i hi
    exact (all_chunks _ id _ hn).1 fun j hj => List.all_eq_true.2 ((h j hj).2 i hi)
  simp only [total_eq, LiveOracle.check, Bool.and_eq_true]
  exact ⟨⟨hA, ⟨hI1, hI2⟩, e1⟩, ⟨hCI, e2⟩, e3⟩

theorem certify_of_parts (w : World) (F : File) {n : Nat} (hn : 0 < n)
    (h : ∀ j, j < n → certifyPart w F n j = true) : certify w F = true := by
  simp only [certifyPart, Bool.and_eq_true] at h
  simp only [certify, Bool.and_eq_true]
  exact ⟨by simpa only [Bool.and_eq_true] using rest_of_parts w F hn fun j hj => (h j hj).1,
    (h 0 hn).2⟩

/-- Part `j` of `n` of `certifyIR`. -/
def certifyPartIR (prog : Program) (k : Nat) (F : File) (n j : Nat) : Bool :=
  match World.ofIR prog k with
  | .ok w => certifyPart w F n j
  | .error _ => false

theorem certifyIR_of_parts {prog : Program} {k : Nat} {F : File} {n : Nat} (hn : 0 < n)
    (h : ∀ j, j < n → certifyPartIR prog k F n j = true) : certifyIR prog k F = true := by
  unfold certifyIR
  unfold certifyPartIR at h
  split
  · next w hw =>
    simp only [hw] at h
    exact certify_of_parts w F hn h
  · next hw => simp only [hw] at h; exact absurd (h 0 hn) (by simp)

end SpockCert
