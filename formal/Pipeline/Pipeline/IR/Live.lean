import Pipeline.IR.Check
import Pipeline.Live

/-!
# Liveness through the IR: `◇□P` and `P ~> Q` on IR values

`view c` is a lowered program's context as the checks of `Pipeline/Live.lean` and
`Pipeline/Refine.lean` read a system: IR values compared by `cmpS`, and the reference
evaluator's answers for the initial states, the successors, and the successors by each entry
of the program's `model.fair` (`runAction`). An IR error is `none`: a check fails on it.

`view_sound` and `view_fair` (`Pipeline/IR/Refine.lean`) say what the view means for the Typed TLA model, from `Lowers`
and `LowersFair`: a state is represented by its encoding, when canonical. Each list the
evaluator answers with holds exactly the encodings of the model's successors (`sim_a`'s three
clauses, as `Listed`), and `enc_inj` makes "the state changed" the same statement on both
sides. So the checks' theorems, proved once on views, give `Stab` and `LeadsTo` of the model.

`verifyStabIR` and `verifyLeadsIR` lower the model with the property's state predicates as
functions of the state (read with `callFn`), search the IR states, compute the rank on them,
and check. The search and the rank are untrusted. A model of more than `cap` nodes (as the
tree the lowering visits) is rejected before it is lowered.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx runAction maxDepth)
open SpockCert (callFn)

theorem cmpS_exact : Exact cmpS := fun a b =>
  ⟨cmpS_eq, fun e => by subst e; simp [cmpS, SpockIR.Val.cmp_refl, SpockIR.Val.eqB_refl]⟩

/-- **A context as the checks read it**: IR values and the reference evaluator's answers. -/
def view (c : Ctx) : View SpockIR.Val where
  cmp := cmpS
  init := c.initStates.toOption
  next := fun x => (c.successors x).toOption
  fair := c.prog.model.fair.map fun o =>
    (o.strong, fun x => (runAction c maxDepth o.action [x]).toOption)

theorem toOption_some {α : Type} {r : SpockIR.M α} {a : α} (h : r.toOption = some a) :
    r = .ok a := by
  cases r <;> simp [Except.toOption] at h
  rw [h]

/-- `sim_a`'s three clauses are what a view's list means. -/
theorem Listed.lists {r : List Val × Bool} {l : List SpockIR.Val} (h : Listed r l) :
    Lists enc Canon (· ∈ r.1) l :=
  ⟨h.2.1, fun w hw => by obtain ⟨s, hs, e⟩ := h.2.2 w hw; exact ⟨s, hs, e⟩⟩

section sound
variable {M : Model} {c : Ctx}

/-- **The view of a context that lowers `M` is a view of `M`**, with a canonical state
represented by its encoding. -/
theorem view_sound (hL : Lowers M c) : (view c).Sound enc Canon M.Init M.Next where
  cmp := cmpS_exact
  inj := fun _ _ ha hb h => enc_inj ha hb h
  init := fun _ h => (hL.init (toOption_some h)).lists
  next := fun _ _ hs h => (hL.next hs (toOption_some h)).lists

/-- A tree that `checkIR` accepts holds the encodings of the reachable states. -/
theorem checkIR_closed {t : ITree} (hL : Lowers M c) (h : checkIR c t = true) :
    Closed enc Canon M.Init M.Next (· ∈ t.toList) := by
  simp only [checkIR, Bool.and_eq_true] at h
  exact ⟨(checkGlobalIR_sound hL h.1).2, fun s s' hc hs hn =>
    (checkAtIR_sound hL hc (Tree.all_sound h.2 _ hs)).2 s' hn⟩

end sound

/-- Function `i` of a state. -/
def fnVal (c : Ctx) (i : SpockIR.FnId) (x : SpockIR.Val) : Option SpockIR.Val :=
  (callFn c i [x]).toOption

/-- Function `i` of a state, as a predicate: an answer that is not a Boolean is none. -/
def fnBool (c : Ctx) (i : SpockIR.FnId) (x : SpockIR.Val) : Option Bool :=
  match callFn c i [x] with
  | .ok (.bool b) => some b
  | _ => none

theorem fnVal_sound {M : Model} {f : Expr} {c : Ctx} {i : SpockIR.FnId} (hf : LowersFn M f c i)
    {s : Val} {u : SpockIR.Val} (hs : Canon s) (h : fnVal c i (enc s) = some u) :
    ∃ v, M.ev (Model.env s) f = .ok v ∧ Canon v ∧ enc v = u :=
  hf hs (toOption_some h)

theorem fnBool_sound {M : Model} {φ : Expr} {c : Ctx} {i : SpockIR.FnId}
    (hf : LowersFn M φ c i) :
    PredSound enc Canon (fun s => M.ev (Model.env s) φ = .ok (.bool true)) (fnBool c i) := by
  intro s b hs h
  unfold fnBool at h
  split at h
  · next b' hb =>
    cases h
    obtain ⟨v, hv, hc, he⟩ := hf hs hb
    show M.ev (Model.env s) φ = .ok (.bool true) ↔ _
    rw [hv, enc_bool hc he]
    simp
  · cases h

/-! ## `verifyStabIR`, `verifyLeadsIR` -/

/-- Run `check` on the lowering of `M` with the functions `fns` and on the tree of its IR
states, after the closure check. A model of more than `cap` nodes is rejected. -/
def onIR (M : Model) (fns : List Expr) (frame fuel cap : Nat) (check : Ctx → ITree → Bool) :
    Bool :=
  match lowerWithin M frame fns cap with
  | some P => let t := searchIR (ctxOf P) fuel; checkIR (ctxOf P) t && check (ctxOf P) t
  | none => false

/-- What `onIR` gives: a context that lowers the model and its functions, a tree that
`checkIR` accepts, and the check on it. -/
theorem onIR_sound {M : Model} {fns : List Expr} {frame fuel cap : Nat}
    {check : Ctx → ITree → Bool} (h : onIR M fns frame fuel cap check = true) :
    ∃ c t, LowersFair M c ∧ (∀ (j : Nat) f, fns[j]? = some f → LowersFn M f c (fnAt M fns j)) ∧
      checkIR c t = true ∧ check c t = true := by
  unfold onIR at h
  split at h
  · next P hP =>
    simp only [Bool.and_eq_true] at h
    have hP := lowerWithin_some hP
    exact ⟨_, _, lowerModel_fair hP, fun _ _ hj => lowerModel_fn hP hj, h.1, h.2⟩
  · cases h

/-- **`◇□P` through the IR**: lower `M` with `P` as a function of the state (`fnAt`), search,
rank and check on IR values. `fuel` bounds the search's depth and the rank's rounds. -/
def verifyStabIR (M : Model) (P : Expr) (frame : Nat := 32) (fuel : Nat := 1000)
    (cap : Nat := lowerCap) : Bool :=
  onIR M [P] frame fuel cap fun c t => (view c).stabOn (fnBool c (fnAt M [P] 0)) t fuel

/-- **`P ~> Q` through the IR**, with `P` and `Q` as functions of the state. -/
def verifyLeadsIR (M : Model) (P Q : Expr) (frame : Nat := 32) (fuel : Nat := 1000)
    (cap : Nat := lowerCap) : Bool :=
  onIR M [P, Q] frame fuel cap fun c t =>
    (view c).leadsOn (fnBool c (fnAt M [P, Q] 0)) (fnBool c (fnAt M [P, Q] 1)) t fuel

/-- **The `◇□` verdict through the IR is a verdict about the Typed TLA model.** -/
theorem verifyStabIR_sound {M : Model} {P : Expr} {frame fuel cap : Nat}
    (h : verifyStabIR M P frame fuel cap = true) : Safe M ∧ Stab M P := by
  obtain ⟨c, t, hL, hf, hT, hS⟩ := onIR_sound h
  exact ⟨checkIR_sound hL.lowers hT, View.stab_sound (view_sound hL.lowers)
    (fnBool_sound (hf 0 P rfl)) (checkIR_closed hL.lowers hT) hS⟩

/-- **The leads-to verdict through the IR is a verdict about the Typed TLA model.** -/
theorem verifyLeadsIR_sound {M : Model} {P Q : Expr} {frame fuel cap : Nat}
    (h : verifyLeadsIR M P Q frame fuel cap = true) : Safe M ∧ LeadsTo M P Q := by
  obtain ⟨c, t, hL, hf, hT, hS⟩ := onIR_sound h
  exact ⟨checkIR_sound hL.lowers hT, View.leads_sound (view_sound hL.lowers)
    (fnBool_sound (hf 0 P rfl)) (fnBool_sound (hf 1 Q rfl)) (checkIR_closed hL.lowers hT) hS⟩

end Pipeline.IR
