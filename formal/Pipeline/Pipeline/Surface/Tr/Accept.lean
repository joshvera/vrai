import Pipeline.Surface.Tr.Fx

/-!
# Acceptance is one pass: `check`, then the typed translation (F0019 S4e, part (B))

The Lean front end accepts a model of a source graph when `check` accepts it (`Front.run`),
the typed translator gives it (`trFull`), and spock's handle discipline holds on its steps
(`disciplineOf`). `accept` is that pass, and nothing else in Lean decides acceptance: a
translator refusal is a refusal of the model, as a type error is.

Part (B) of the S4e theorem, "`check` accepts ⇒ the translation succeeds", therefore holds by
definition (`accept_iff`), the way a dependent-type elaborator's checking produces the core term
it checks. What is left to show is that this acceptance is not narrower than spock's: CI shows
it on the corpus (`pipeline trcensus`, `elabdiff.py census`) and on spock's check cases
(`elabdiff.py trir`, with the ledger `ci/tr_refused_cases.txt`), and `surface d0` shows `check`
alone accepts what `lower.rs` accepts. Part (A) is `accept_typed`.

A property the translator does not model (a past-time or branching operator) does not refuse
the model: it is listed in `TFull.propErrs` with the reason, and no verdict speaks about it.
-/

namespace Pipeline.Surface.Tr

/-- **The Lean front end's acceptance of model `m` of a source graph**: `check`, the typed
translation, and spock's handle discipline on the steps. -/
def accept (g : _root_.Surface.Graph) (m : String) : E TFull := do
  let some entry := g.files.head? | throw "no entry file"
  let st ← Front.run g m
  let t ← trFull st
  -- Erased only for a model with effects: the erased tree is what `Handles` reads.
  disciplineOf st (SurfaceErase.file entry.ast) m
  return t

/-- **Part (B), by definition**: a model is accepted exactly when its entry file exists, `check`
accepts it, the typed translation succeeds on `check`'s state, and the handle discipline holds.
The translation is never refused after acceptance, because it is part of acceptance. -/
theorem accept_iff {g : _root_.Surface.Graph} {m : String} {t : TFull} :
    accept g m = .ok t ↔ ∃ entry st, g.files.head? = some entry ∧ Front.run g m = .ok st ∧
      trFull st = .ok t ∧ disciplineOf st (SurfaceErase.file entry.ast) m = .ok () := by
  cases hf : g.files.head? with
  | none => simp [accept, hf, throw, throwThe, MonadExceptOf.throw]
  | some entry =>
    cases hr : Front.run g m with
    | error e => simp [accept, hf, hr, Except.bind, bind]
    | ok st =>
      cases ht : trFull st with
      | error e => simp [accept, hf, hr, ht, Except.bind, bind]
      | ok t' =>
        cases hd : disciplineOf st (SurfaceErase.file entry.ast) m with
        | error e => simp [accept, hf, hr, ht, hd, Except.bind, bind]
        | ok u =>
          simp [accept, hf, hr, ht, hd, Except.bind, bind, pure, Except.pure, eq_comm]

/-- **Part (A) on the accepted model**: every model the front end accepts is well typed. -/
theorem accept_typed {g : _root_.Surface.Graph} {m : String} {t : TFull}
    (_ : accept g m = .ok t) : t.model.M.Typed t.model.S := t.model.ok

/-- Acceptance includes `check`'s: the front end accepts no model `check` refuses. -/
theorem check_of_accept {g : _root_.Surface.Graph} {m : String} {t : TFull}
    (h : accept g m = .ok t) : ∃ st, Front.run g m = .ok st ∧ trFull st = .ok t := by
  obtain ⟨_, st, _, hr, ht, _⟩ := accept_iff.1 h
  exact ⟨st, hr, ht⟩

end Pipeline.Surface.Tr
