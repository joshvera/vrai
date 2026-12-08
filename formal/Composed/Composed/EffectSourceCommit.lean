import Composed.EffectSourcePrefix

/-!
# The discipline on source terms: opacity, linearity and commit in one statement

`EffectSource.lean` states opacity and linearity as the type system `WT` of a calculus with
handles as values; `EffectCommit.lean` states commit on `Prog`. This file states commit on
source terms and joins the two.

* `SCommitted e`: the commit rule on a term, by recursion on it. Before the first `op` any step
  is allowed; after one, every `act` is `Act.NoGuard` from every state and for every argument
  list. `SOpFree`, `SNoGuard` and `SOneOp` are the same recursions as on `Prog`.
* `committed_trans`, `oneOp_trans`: the translation of a committed term is `Prog.Committed`, and
  of a one-operation term `Prog.OneOp`.
* `source_commit`: a well-typed, committed term, whose translation's later operations do not
  block where reached, that halts (`SHalts`) and has no failing run: the source run that stands
  at a prefix (`SPrefix`) goes on to a good end (`SVia`). The model-side statement. Its
  hypothesis on later operations is `Prog.OpsLive` of the translation; a source form of
  `OpsLive` is not defined.
* `source_commit_oneOp`: the same for a term with one operation per run, with no hypothesis on
  the translation.
* `discipline`, **the headline**: a well-typed, committed term run by a driver whose operations
  always return and which simulates the model's handler. The driver's run that stands at a
  prefix goes on to an end; if the end is good, the handle it returns is the initial one after
  the whole log (the frame), and the model has a run of the same term with the same log, datum
  and workload state and a related handle. No translation is named: the statement is about
  `SEval`, `SPrefix`, `SVia` and `SHalts`. `WT` gives adequacy, the frame and representation
  independence; `SCommitted` gives the continuation.

Limits: those of the two files. In particular `SHalts` and the absence of failures are assumed
for all runs from the start, and the reading of the surface language as terms is not
formalised.
-/

namespace Composed

namespace Source

open Prog

variable {E : Type → Type} {ρ ε D τ : Type}

/-! ## The commit rule on terms -/

/-- The term contains no operation. -/
def SOpFree : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ _ _ k => SOpFree k
  | .op _ _ _ _ _ _ _ => False
  | .cp _ _ k => SOpFree k
  | .ite _ _ e₁ e₂ => SOpFree e₁ ∧ SOpFree e₂
  | .bnd _ _ e₁ e₂ => SOpFree e₁ ∧ SOpFree e₂
  | .iter _ _ _ b => SOpFree b
  | .forge _ _ _ _ k => SOpFree k

/-- No step of the term is a guard, whatever its arguments. -/
def SNoGuard : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ a _ k => (∀ ds, (a ds).NoGuard) ∧ SNoGuard k
  | .op _ _ _ _ _ _ k => SNoGuard k
  | .cp _ _ k => SNoGuard k
  | .ite _ _ e₁ e₂ => SNoGuard e₁ ∧ SNoGuard e₂
  | .bnd _ _ e₁ e₂ => SNoGuard e₁ ∧ SNoGuard e₂
  | .iter _ _ _ b => SNoGuard b
  | .forge _ _ _ _ k => SNoGuard k

/-- **The commit rule on source terms.** The term's own steps that may run after an operation
are no guards. A block's second part runs after an operation unless the first part contains
none; a loop that contains an operation has no guard at all. -/
def SCommitted : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ _ _ k => SCommitted k
  | .op _ _ _ _ _ _ k => SNoGuard k
  | .cp _ _ k => SCommitted k
  | .ite _ _ e₁ e₂ => SCommitted e₁ ∧ SCommitted e₂
  | .bnd _ _ e₁ e₂ => (SOpFree e₁ ∧ SCommitted e₂) ∨ (SCommitted e₁ ∧ SNoGuard e₂)
  | .iter _ _ _ b => SOpFree b ∨ SNoGuard b
  | .forge _ _ _ _ k => SCommitted k

/-- At most one operation per run. -/
def SOneOp : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ _ _ k => SOneOp k
  | .op _ _ _ _ _ _ k => SOpFree k
  | .cp _ _ k => SOneOp k
  | .ite _ _ e₁ e₂ => SOneOp e₁ ∧ SOneOp e₂
  | .bnd _ _ e₁ e₂ => (SOpFree e₁ ∧ SOneOp e₂) ∨ (SOneOp e₁ ∧ SOpFree e₂)
  | .iter _ _ _ b => SOpFree b
  | .forge _ _ _ _ k => SOneOp k

theorem opFree_trans : ∀ (e : Tm E ρ ε D) (δ : Var → D), SOpFree e → (trans e δ).OpFree := by
  intro e
  induction e with
  | ret x h => intro δ _; exact True.intro
  | act x a ys k ih => intro δ h; exact ⟨True.intro, fun d => ih _ h⟩
  | op h' x c enc h ys k ih => intro δ h; exact h.elim
  | cp y x k ih => intro δ h; exact ih _ h
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ h
    simp only [trans]
    split
    · exact ih₁ _ h.1
    · exact ih₂ _ h.2
  | bnd h' x e₁ e₂ ih₁ ih₂ => intro δ h; exact ⟨ih₁ _ h.1, fun d => ih₂ _ h.2⟩
  | iter dec x h b ih => intro δ hb a; exact ⟨ih _ hb, fun _ => True.intro⟩
  | forge τ' h mk ys k ih => intro δ h; exact ih _ h

theorem noGuard_trans : ∀ (e : Tm E ρ ε D) (δ : Var → D), SNoGuard e → (trans e δ).NoGuard := by
  intro e
  induction e with
  | ret x h => intro δ _; exact Act.noGuard_det
  | act x a ys k ih => intro δ h; exact ⟨h.1 _, fun d => ih _ h.2⟩
  | op h' x c enc h ys k ih => intro δ h; exact ⟨True.intro, fun r => ih _ h⟩
  | cp y x k ih => intro δ h; exact ih _ h
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ h
    simp only [trans]
    split
    · exact ih₁ _ h.1
    · exact ih₂ _ h.2
  | bnd h' x e₁ e₂ ih₁ ih₂ => intro δ h; exact ⟨ih₁ _ h.1, fun d => ih₂ _ h.2⟩
  | iter dec x h b ih => intro δ hb a; exact ⟨ih _ hb, fun _ => Act.noGuard_det⟩
  | forge τ' h mk ys k ih => intro δ h; exact ih _ h

/-- **The source commit rule is the target's.** -/
theorem committed_trans : ∀ (e : Tm E ρ ε D) (δ : Var → D), SCommitted e →
    (trans e δ).Committed := by
  intro e
  induction e with
  | ret x h => intro δ _; exact True.intro
  | act x a ys k ih => intro δ h; exact Or.inl ⟨True.intro, fun d => ih _ h⟩
  | op h' x c enc h ys k ih =>
    intro δ h; exact Or.inr ⟨True.intro, fun r => noGuard_trans k _ h⟩
  | cp y x k ih => intro δ h; exact ih _ h
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ h
    simp only [trans]
    split
    · exact ih₁ _ h.1
    · exact ih₂ _ h.2
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro δ h
    rcases h with h | h
    · exact Or.inl ⟨opFree_trans e₁ _ h.1, fun d => ih₂ _ h.2⟩
    · exact Or.inr ⟨ih₁ _ h.1, fun d => noGuard_trans e₂ _ h.2⟩
  | iter dec x h b ih =>
    intro δ hb
    rcases hb with hb | hb
    · exact Or.inl fun a => ⟨opFree_trans b _ hb, fun _ => True.intro⟩
    · exact Or.inr fun a => ⟨noGuard_trans b _ hb, fun _ => Act.noGuard_det⟩
  | forge τ' h mk ys k ih => intro δ h; exact ih _ h

theorem oneOp_trans : ∀ (e : Tm E ρ ε D) (δ : Var → D), SOneOp e → (trans e δ).OneOp := by
  intro e
  induction e with
  | ret x h => intro δ _; exact True.intro
  | act x a ys k ih => intro δ h; exact Or.inl ⟨True.intro, fun d => ih _ h⟩
  | op h' x c enc h ys k ih =>
    intro δ h; exact Or.inr ⟨True.intro, fun r => opFree_trans k _ h⟩
  | cp y x k ih => intro δ h; exact ih _ h
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro δ h
    simp only [trans]
    split
    · exact ih₁ _ h.1
    · exact ih₂ _ h.2
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro δ h
    rcases h with h | h
    · exact Or.inl ⟨opFree_trans e₁ _ h.1, fun d => ih₂ _ h.2⟩
    · exact Or.inr ⟨ih₁ _ h.1, fun d => opFree_trans e₂ _ h.2⟩
  | iter dec x h b ih => intro δ hb a; exact ⟨opFree_trans b _ hb, fun _ => True.intro⟩
  | forge τ' h mk ys k ih => intro δ h; exact ih _ h

/-! ## Commit on terms -/

/-- **A prefix of a well-typed, committed term extends to a finished run**, and it is the run
that stands at the prefix that goes on. The run may end in a failure. The checker's half is
stated on the translation. -/
theorem source_completes {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} (hwt : WT Γ ℓ e)
    (hrel : Rel Γ ℓ env δ t) (hc : SCommitted e)
    (hl : OpsLive (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) [])
    (hh : SHalts hd ob e env s) {tr : List (Event E)} {w : ρ × τ}
    (hp : SPrefix hd ob e env s tr w) : ∃ tr' o, SVia hd ob e env s tr w tr' o := by
  obtain ⟨y, hy, hcont⟩ := world_of_sprefix hp hwt hrel
  obtain ⟨tr', O, hr⟩ := committed_completes hy (committed_lift _ _ (committed_trans e δ hc)) hl
    (halts_of_shalts hh hwt hrel)
  exact ⟨tr', src O, hcont hr⟩

/-- **Commit on a source term, the model side.** A well-typed, committed term, whose later
operations do not block where they are reached, which halts and has no failing run: the run
that stands at a prefix goes on to a good end. -/
theorem source_commit {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} (hwt : WT Γ ℓ e)
    (hrel : Rel Γ ℓ env δ t) (hc : SCommitted e)
    (hl : OpsLive (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) [])
    (hh : SHalts hd ob e env s)
    (hs : ∀ tr err s', ¬ SEval hd ob e env s tr (.err err s'))
    {tr : List (Event E)} {w : ρ × τ} (hp : SPrefix hd ob e env s tr w) :
    ∃ tr' d t' s', SVia hd ob e env s tr w tr' (.ok (d, t') s') := by
  obtain ⟨tr', o, hv⟩ := source_completes ob hwt hrel hc hl hh hp
  cases o with
  | ok a s' => exact ⟨tr', a.1, a.2, s', hv⟩
  | err err s' => exact (hs _ err s' hv.seval).elim

/-- **One operation per run: the type system and the commit rule alone.** For a term with at
most one operation per run nothing is asked of the model checker, and the statement names no
translation: a well-typed, committed, halting term without failing runs goes on from every
prefix to a good end. -/
theorem source_commit_oneOp {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} (hwt : WT Γ ℓ e)
    (hrel : Rel Γ ℓ env δ t) (hc : SCommitted e) (h1 : SOneOp e) (hh : SHalts hd ob e env s)
    (hs : ∀ tr err s', ¬ SEval hd ob e env s tr (.err err s'))
    {tr : List (Event E)} {w : ρ × τ} (hp : SPrefix hd ob e env s tr w) :
    ∃ tr' d t' s', SVia hd ob e env s tr w tr' (.ok (d, t') s') :=
  source_commit ob hwt hrel hc
    (opsLive_of_oneOp _ (oneOp_lift _ _ (oneOp_trans e δ h1)) (s, t)) hh hs hp

/-! ## The headline -/

/-- **The discipline.** A term that is well typed (opacity and linearity) and committed, run by
a driver `h₁` whose operations always return and which simulates the model's handler `h₂`
through `R`, from handles related by `R`; the term halts under the driver.

Whenever the driver's run has performed the operations `tr` and stands in `w`, that run goes on
to an end `o`, performing `tr'`. If `o` is good, then the handle it returns is the initial one
after the logged operations `tr ++ tr'` in order (the frame), and the model has a run of the
term with the same log, the same datum and workload state, and a handle related by `R`.

So an operation the driver performed is never left without a continuation: the action ends in a
failure, or in a run whose line the model has. Each hypothesis on the term is needed:
`peek_breaks` and `forge_breaks` (opacity), `restore_not_adequate` (linearity),
`sendGuard_driver` (commit). -/
theorem discipline {τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) (ht : Total h₁) (ob₁ : τ₁ → D) (ob₂ : τ₂ → D)
    {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var} (hwt : WT Γ ℓ e) (hc : SCommitted e)
    {δ : Var → D} {env₁ : Env D τ₁} {env₂ : Env D τ₂} {t₁ : τ₁} {t₂ : τ₂}
    (hrel₁ : Rel Γ ℓ env₁ δ t₁) (hrel₂ : Rel Γ ℓ env₂ δ t₂) (hR : R t₁ t₂) {s : ρ}
    (hhalt : SHalts h₁ ob₁ e env₁ s) {tr : List (Event E)} {w : ρ × τ₁}
    (hp : SPrefix h₁ ob₁ e env₁ s tr w) :
    ∃ tr' o, SVia h₁ ob₁ e env₁ s tr w tr' o ∧
      ∀ d t₁' s', o = .ok (d, t₁') s' →
        Replay h₁ (tr ++ tr') t₁ t₁' ∧
        ∃ t₂', SEval h₂ ob₂ e env₂ s (tr ++ tr') (.ok (d, t₂') s') ∧ R t₁' t₂' := by
  obtain ⟨tr', o, hv⟩ := source_completes ob₁ hwt hrel₁ hc
    (opsLive_of_total (total_at _ ht) _ _ _) hhalt hp
  refine ⟨tr', o, hv, fun d t₁' s' ho => ?_⟩
  subst ho
  exact ⟨frame hwt hrel₁ hv.seval,
    representation_independence hh ob₁ ob₂ hwt hrel₁ hrel₂ hR hv.seval⟩

end Source

end Composed
