/-
Certificates for Spock refinements (F0014 §2): the `CertOracle` and `ProgressOracle` of a
Spock model and the spec it refines, defined by the Lean IR evaluator (`SpockIR.Eval`), and
`certify`, one Boolean check of a certificate file, with its soundness theorem
`certify_sound`.

Trust. The specs here are *defined* by the evaluator, whose functions are `partial`, so they
are opaque constants and every theorem below holds of whatever they compute. That they render
Spock's semantics is tested (the walk diff, `spockir.yml`), not proved. `spockcert` runs
`certify` as compiled code; no theorem about a given file is produced. The decoding of the IR
and of the file into a `World` and a `File` is glue outside the theorem: a wrong decoding
yields a true theorem about a different pair of specs.
-/
import SpockIR
import Cert.ProgressLex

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
def C (i : w.I) : action Val := fun s s' => w.A i (w.f s) (w.f s')
def Q (i : w.I) : Val → Prop := fun s => w.enabledB w.spec[i] (w.f s) = true
def H (k : w.K) : action Val := fun s s' => w.angleB w.helpers[k] s s' = true

/-- The model: its initial states, and its steps. -/
def concrete : Spec Val where
  init := fun s => s ∈ w.initsL
  next := fun s s' => s' ∈ w.succL s

/-- The spec it refines, over the spec's states. -/
def abstract : Spec Val where
  init := fun a => a ∈ w.absInits
  next := fun a b => b ∈ w.absSucc a

def oracle : CertOracle Val Val Val w.I where
  concrete := w.concrete
  abstract := w.abstract
  obs_c := w.f
  obs_a := id
  C := w.C
  A := w.A
  Q := w.Q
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
  CB := fun i s s' => w.angleB w.spec[i] (w.f s) (w.f s')
  CB_complete := fun _ _ _ h => h
  AB := fun i a b => w.angleB w.spec[i] a b
  AB_sound := fun _ _ _ h => h
  enB := fun i a => w.enabledB w.spec[i] a
  enB_complete := fun _ _ ⟨b, hb⟩ => (w.enabledB_iff _ _).2 ⟨b, hb⟩
  QB := fun i s => w.enabledB w.spec[i] (w.f s)
  QB_sound := fun _ _ h => h

def progress (i : w.I) : ProgressOracle w.K (w.Q i) (w.C i) where
  H := w.H
  QB := fun s => w.enabledB w.spec[i] (w.f s)
  QB_complete := fun _ h => h
  CB := fun s s' => w.angleB w.spec[i] (w.f s) (w.f s')
  CB_sound := fun _ _ h => h
  HB := fun k s s' => w.angleB w.helpers[k] s s'
  HB_complete := fun _ _ _ h => h
  HenB := fun k s => w.enabledB w.helpers[k] s
  HenB_sound := fun _ _ h => (w.enabledB_iff _ _).1 h

end World

/-- A certificate, aligned with a `World` by the loader: edges and initial states by their
    position in the oracle's `succ` and `inits`, rankings by the World's spec instances. An
    out-of-range index fails the check. -/
structure File where
  st : Array Val
  rep : Array Val
  ini : Array Nat
  tgt : Array (Array Nat)
  seg : Array (Array (List Val))
  /-- Per node, per edge, per spec instance. -/
  wit : Array (Array (Array Nat))
  /-- Per spec instance, per node: `[(rank, helper)]`, or `[]` outside `Q`. -/
  levels : Array (Array (List (Nat × Nat)))

namespace File

variable {w : World} (F : File)

def cert (w : World) (F : File) : Cert Val Val w.I where
  size := F.st.size
  st := fun n => F.st.getD n default
  rep := fun n => F.rep.getD n default
  ini := fun k => F.ini.getD k F.st.size
  tgt := fun n k => (F.tgt.getD n #[]).getD k F.st.size
  seg := fun n k => (F.seg.getD n #[]).getD k []
  wit := fun i n k => ((F.wit.getD n #[]).getD k #[]).getD i.val 0

def rank (w : World) (F : File) (i : w.I) : LexRanking w.K where
  depth := 1
  lv := fun n => ((F.levels.getD i.val #[]).getD n []).map fun (r, h) =>
    (r, if hh : h < w.helpers.size then some ⟨h, hh⟩ else none)

end File

/-- The whole check: the certificate graph (`check`, `checkIrrefl`) and, per spec fairness
    instance, the weak lexicographic ranking with every helper weakly fair. Strong spec
    fairness is refused (F0014 rev 1). -/
def certify (w : World) (F : File) : Bool :=
  w.spec.all (fun i => !i.strong) &&
  w.oracle.check (F.cert w) && w.oracle.checkIrrefl (F.cert w) &&
  (List.finRange w.spec.size).all fun i =>
    (w.progress i).lexCheck w.oracle (F.cert w) (fun _ => false) false (F.rank w i)

/-- **Soundness of `certify`.** Every behavior of the model (`Init ∧ □[Next]`) in which each
    of the model's fairness conditions holds weakly has a behavior of the refined spec, with
    the model's states mapped by `f` equal to the spec's up to stuttering, in which each of
    the spec's fairness conditions holds weakly. -/
theorem certify_sound (w : World) (F : File) (h : certify w F = true)
    (e : exec Val) (he : w.concrete.safety_stutter e)
    (hfair : ∀ k, weak_fairness (w.H k) e) :
    ∃ ea, w.abstract.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea := by
  simp only [certify, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hc⟩, hi⟩, hl⟩ := h
  obtain ⟨ea, hs, g, hx, -, hw, -⟩ :=
    CertOracle.refines_live (κ := w.K) w.oracle (F.cert w) hc hi (fun _ => false)
      (fun i => w.progress i) (fun _ => True) (fun _ => False) (F.rank w) (F.rank w)
      (fun i _ => hl i (List.mem_finRange i)) (fun _ hf => hf.elim) e he (fun _ k => hfair k)
  exact ⟨ea, hs, ⟨g, hx⟩, fun i => hw i trivial⟩

end SpockCert
