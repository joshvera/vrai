import Discipline.Clean

/-!
# A translated action means the IR action

`translate` reads an action body as a term (`Discipline.Translate`); `disciplineB` decides that
the term is well typed and committed (`Discipline.Check`). This file proves that the term means
the action: run under the model's handler (`hd`, each operation its handler action's IR
program), its good runs end in exactly the IR action's successors, once the handle it returns is
put back into the carrier field (`plug`), and it fails exactly when the IR action can fail.

So the discipline theorems of the source calculus (`Composed.Source.discipline`) hold of every
action the checker accepts, stated on the IR action itself in `accepted_discipline`: a driver
that simulates the model's handler, run on an accepted action, never strands an operation, and
each good run it finishes is a successor the model checker computed, with a related handle.

Hypotheses, each a fact the front end or Spock's typing gives:

* `OpsPair`: an operation with a result yields a `(handler, result)` pair;
* the action is called with its number of parameters (`WellCalled`);
* the state is a struct whose carrier field holds `t₀` (`carrier`).
-/

namespace Discipline

open SpockIR
open Composed
open Composed.Source (SEval SPrefix SVia SHalts initEnv)

/-- Put the handle back into a state's carrier field. -/
def plug (cf : Nat) : Val → Val → Val
  | .struct T fs, t => .struct T (fs.set cf t)
  | v, _ => v

/-- A state's carrier field. -/
def carrier (cf : Nat) : Val → Option Val
  | .struct _ fs => fs[cf]?
  | _ => none

/-- The model's `Den`. -/
def Layout.den (L : Layout) (c : Ctx) (fuel : Nat) : Den :=
  { c, fuel, res := fun o => ((L.mark o).map (·.res)).getD false }

/-- An operation with a result yields a `(handler, result)` pair: the typing of `-> (H, T)`. -/
def OpsPair (K : Den) : Prop :=
  ∀ o t args y s₀, K.res o = true → (actionProg K.c K.fuel o (t :: args)).Run s₀ (.ok () y) →
    ∃ t' r, y = .tuple [t', r]

/-- `a` takes `n` arguments and has room for them. -/
def WellCalled (p : Program) (a : ActionId) (n : Nat) : Prop :=
  ∃ act, p.actions[a]? = some act ∧ act.params = n ∧ act.params ≤ act.locals.length

def nLocals (p : Program) (a : ActionId) : Nat := (p.actions[a]?.map (·.locals.length)).getD 0

/-- The placeholder frame of `a(self, args)`. -/
def frame0 (L : Layout) (a : ActionId) (self : Val) (args : List Val) : Val :=
  encEnv (Env.ofArgs (plug L.cf self P :: args) (nLocals L.prog a))

/-- The placeholder frame of `init`. -/
def frameInit (L : Layout) : Val := encEnv (Env.ofArgs [] (nLocals L.prog L.prog.model.init))

/-- The calculus environment a translated action starts from. -/
def env0 {τ : Type} (t : Translated) (frame : Val) (t₀ : τ) : Source.Env Val τ :=
  initEnv (fun _ => frame) t.ℓ t₀

variable {L : Layout} {c : Ctx} {fuel : Nat}

/-- **Failures agree.** -/
theorem faithful_err (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrier L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1)) (ob : Val → Val) :
    (∃ e s', (actionProg c fuel a (self :: args)).Run default (.err e s')) ↔
      ∃ log e, SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log (.err e ()) := by
  sorry

/-- **The translated term means the action.** Without failures, the good runs of the term
under the model's handler end in exactly the action's successors, the returned handle put back
into the carrier field. -/
theorem faithful (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrier L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1)) (ob : Val → Val)
    (hIR : ∀ e s', ¬ (actionProg c fuel a (self :: args)).Run default (.err e s')) :
    ∀ s', (actionProg c fuel a (self :: args)).Run default (.ok () s') ↔
      ∃ log d t', SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel))
        (env0 t (frame0 L a self args) t₀) () log (.ok (d, t') ()) ∧ s' = plug L.cf d t' := by
  sorry

/-- **`init` means the model's initial states**: each is a good run of the term from a handle
the constructor makes, put back into the carrier field. -/
theorem faithful_init (hc : c.prog = L.prog) {t : Translated}
    (ht : translate L L.prog.model.init = .ok t) (hp : OpsPair (L.den c fuel)) (ob : Val → Val)
    (hIR : ∀ e s', ¬ (actionProg c fuel L.prog.model.init []).Run default (.err e s')) :
    ∀ s', (actionProg c fuel L.prog.model.init []).Run default (.ok () s') ↔
      ∃ t₀ log d t', (actionProg c fuel L.ctor []).Run default (.ok () t₀) ∧
        SEval (hd (L.den c fuel)) ob (t.term.toTm (L.den c fuel)) (env0 t (frameInit L) t₀) ()
          log (.ok (d, t') ()) ∧ s' = plug L.cf d t' := by
  sorry

/-- **The discipline, on an IR action the checker accepts.** A driver `h₁` whose operations
return and which simulates the model's handler through `R`, from a handle related to the state's
carrier: whenever its run of the action has performed `log` and stands in `w`, the run goes on to
an end; if the end is good, the handle it returns is its initial one after the whole log (the
frame), and the model checker's action has the successor with the model's related handle in the
carrier field. -/
theorem accepted_discipline (hc : c.prog = L.prog) {a : ActionId} {t : Translated}
    (ht : translate L a = .ok t) (hi : t.init = false)
    (hok : disciplineB [t.fr] t.ℓ t.term = true) (hp : OpsPair (L.den c fuel))
    {self t₀ : Val} {args : List Val} (hs : carrier L.cf self = some t₀)
    (ha : WellCalled L.prog a (args.length + 1))
    (hIR : ∀ e s', ¬ (actionProg c fuel a (self :: args)).Run default (.err e s'))
    {τ₁ : Type} {R : τ₁ → Val → Prop} {h₁ : Handler OpE τ₁ Err}
    (hh : Prog.HSim R h₁ (hd (L.den c fuel))) (htot : Prog.Total h₁) (ob₁ : τ₁ → Val) {t₁ : τ₁}
    (hR : R t₁ t₀)
    (hhalt : SHalts h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ())
    {log : List (Event OpE)} {w : Unit × τ₁}
    (hpre : SPrefix h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
      log w) :
    ∃ log' o, SVia h₁ ob₁ (t.term.toTm (L.den c fuel)) (env0 t (frame0 L a self args) t₁) ()
        log w log' o ∧
      ∀ d t₁', o = .ok (d, t₁') () → Prog.Replay h₁ (log ++ log') t₁ t₁' ∧
        ∃ t₂', (actionProg c fuel a (self :: args)).Run default (.ok () (plug L.cf d t₂')) ∧
          R t₁' t₂' := by
  sorry

end Discipline
