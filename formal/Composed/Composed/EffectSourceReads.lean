import Composed.EffectSourceCommit
import Composed.EffectCommitReads

/-!
# The discipline on source terms, with reads

`EffectSourceCommit.lean` states commit on terms with every operation a commit point. This file
lets a set `Rd` of operations not commit (`EffectCommitReads.lean`): a read
(`fn r(&self) -> T`, F0014 rev 2.14) gives a value of the handler's state and leaves the handler
as it was, so a guard after it is allowed. In the calculus a read is an `op` that rebinds the
live handle to itself (`op ℓ x c enc ℓ ys k`); `WT` is unchanged.

* `SCommittedR Rd e`: `SCommitted` with operations of `Rd` not counted: code that runs after
  operations of `Rd` only may block. `scommittedR_of_scommitted`: a committed term is committed
  with any `Rd`.
* `committedR_trans`: the translation of such a term is `Prog.CommittedR`.
* `source_completesR`: a source prefix of a well-typed term committed with `Rd` goes on to a
  finished run, or every operation it performed is in `Rd`; then, under a handler pure on `Rd`,
  it stands with the handle it started with (`sprefix_reads_state`).
* `disciplineR`, the headline with reads: `discipline` for a term committed with `Rd`. The
  driver's run that stands at a prefix goes on to an end (with the frame and the model's run,
  as in `discipline`), or it performed reads only and, if the driver is pure on `Rd`, its
  handle is the one it started with: nothing happened on the implementation's side.
-/

namespace Composed

namespace Source

open Prog

variable {E : Type → Type} {ρ ε D τ : Type}

section Defs

variable (Rd : ∀ {γ : Type}, E γ → Prop)

/-- Every operation of the term is in `Rd`, whatever its arguments. -/
def SOpFreeR : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ _ _ k => SOpFreeR k
  | .op _ _ c _ _ _ k => (∀ ds, Rd (c ds)) ∧ SOpFreeR k
  | .cp _ _ k => SOpFreeR k
  | .ite _ _ e₁ e₂ => SOpFreeR e₁ ∧ SOpFreeR e₂
  | .bnd _ _ e₁ e₂ => SOpFreeR e₁ ∧ SOpFreeR e₂
  | .iter _ _ _ b => SOpFreeR b
  | .forge _ _ _ _ k => SOpFreeR k

/-- **The commit rule on source terms, with reads.** As `SCommitted`, but an operation of `Rd`
is not a commit point: what follows it is only as restricted as what precedes it. -/
def SCommittedR : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ _ _ k => SCommittedR k
  | .op _ _ c _ _ _ k => ((∀ ds, Rd (c ds)) ∧ SCommittedR k) ∨ SNoGuard k
  | .cp _ _ k => SCommittedR k
  | .ite _ _ e₁ e₂ => SCommittedR e₁ ∧ SCommittedR e₂
  | .bnd _ _ e₁ e₂ => (SOpFreeR Rd e₁ ∧ SCommittedR e₂) ∨ (SCommittedR e₁ ∧ SNoGuard e₂)
  | .iter _ _ _ b => SOpFreeR Rd b ∨ SNoGuard b
  | .forge _ _ _ _ k => SCommittedR k

end Defs

variable {Rd : ∀ {γ : Type}, E γ → Prop}

theorem sopFreeR_of_sopFree : ∀ {e : Tm E ρ ε D}, SOpFree e → SOpFreeR Rd e := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x a ys k ih => intro h; exact ih h
  | op => intro h; exact h.elim
  | cp y x k ih => intro h; exact ih h
  | ite p x e₁ e₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | iter dec x h b ih => intro hb; exact ih hb
  | forge τ' h mk ys k ih => intro h; exact ih h

theorem scommittedR_of_noGuard : ∀ {e : Tm E ρ ε D}, SNoGuard e → SCommittedR Rd e := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x a ys k ih => intro h; exact ih h.2
  | op h' x c enc h ys k ih => intro hn; exact Or.inr hn
  | cp y x k ih => intro h; exact ih h
  | ite p x e₁ e₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ => intro h; exact Or.inr ⟨ih₁ h.1, h.2⟩
  | iter dec x h b ih => intro hb; exact Or.inr hb
  | forge τ' h mk ys k ih => intro h; exact ih h

/-- A committed term is committed with any set of reads. -/
theorem scommittedR_of_scommitted : ∀ {e : Tm E ρ ε D}, SCommitted e → SCommittedR Rd e := by
  intro e
  induction e with
  | ret => intro _; exact True.intro
  | act x a ys k ih => intro h; exact ih h
  | op h' x c enc h ys k ih => intro hn; exact Or.inr hn
  | cp y x k ih => intro h; exact ih h
  | ite p x e₁ e₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    rintro (h | h)
    · exact Or.inl ⟨sopFreeR_of_sopFree h.1, ih₂ h.2⟩
    · exact Or.inr ⟨ih₁ h.1, h.2⟩
  | iter dec x h b ih =>
    rintro (hb | hb)
    · exact Or.inl (sopFreeR_of_sopFree hb)
    · exact Or.inr hb
  | forge τ' h mk ys k ih => intro h; exact ih h

theorem opFreeR_trans : ∀ (e : Tm E ρ ε D) (δ : Var → D), SOpFreeR Rd e →
    OpFreeR Rd (trans e δ) := by
  intro e
  induction e with
  | ret x h => intro δ _; exact True.intro
  | act x a ys k ih => intro δ h; exact ⟨True.intro, fun d => ih _ h⟩
  | op h' x c enc h ys k ih => intro δ h; exact ⟨h.1 _, fun r => ih _ h.2⟩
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

/-- **The source commit rule with reads is the target's.** -/
theorem committedR_trans : ∀ (e : Tm E ρ ε D) (δ : Var → D), SCommittedR Rd e →
    CommittedR Rd (trans e δ) := by
  intro e
  induction e with
  | ret x h => intro δ _; exact True.intro
  | act x a ys k ih => intro δ h; exact Or.inl ⟨True.intro, fun d => ih _ h⟩
  | op h' x c enc h ys k ih =>
    intro δ h
    rcases h with h | h
    · exact Or.inl ⟨h.1 _, fun r => ih _ h.2⟩
    · exact Or.inr ⟨True.intro, fun r => noGuard_trans k _ h⟩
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
    · exact Or.inl ⟨opFreeR_trans e₁ _ h.1, fun d => ih₂ _ h.2⟩
    · exact Or.inr ⟨ih₁ _ h.1, fun d => noGuard_trans e₂ _ h.2⟩
  | iter dec x h b ih =>
    intro δ hb
    rcases hb with hb | hb
    · exact Or.inl fun a => ⟨opFreeR_trans b _ hb, fun _ => True.intro⟩
    · exact Or.inr fun a => ⟨noGuard_trans b _ hb, fun _ => Act.noGuard_det⟩
  | forge τ' h mk ys k ih => intro δ h; exact ih _ h

/-- **A source prefix of reads stands with the handle it started with**, under a handler pure
on `Rd`, for a well-typed term. -/
theorem sprefix_reads_state {hd : Handler E τ ε} {ob : τ → D} (hpure : PureOn Rd id hd)
    {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ}
    (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) {tr : List (Event E)} {w : ρ × τ}
    (hp : SPrefix hd ob e env s tr w) (hrd : ∀ ev ∈ tr, RdEv Rd ev) : w.2 = t := by
  obtain ⟨y, hy, -⟩ := world_of_sprefix hp hwt hrel
  exact prefixL_pure_state (g := Prod.snd) (pureOn_world hpure) hy (stateFree_inWorld _) hrd

/-- **A prefix of a well-typed term committed with reads extends to a finished run, or it
performed reads only.** As `source_completes`. -/
theorem source_completesR {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} (hwt : WT Γ ℓ e)
    (hrel : Rel Γ ℓ env δ t) (hc : SCommittedR Rd e)
    (hl : OpsLive (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) [])
    (hh : SHalts hd ob e env s) {tr : List (Event E)} {w : ρ × τ}
    (hp : SPrefix hd ob e env s tr w) :
    (∃ tr' o, SVia hd ob e env s tr w tr' o) ∨ ∀ ev ∈ tr, RdEv Rd ev := by
  obtain ⟨y, hy, hcont⟩ := world_of_sprefix hp hwt hrel
  rcases committedR_completes hy (committedR_lift _ _ (committedR_trans e δ hc)) hl
      (halts_of_shalts hh hwt hrel) with ⟨tr', O, hr⟩ | hrd
  · exact Or.inl ⟨tr', src O, hcont hr⟩
  · exact Or.inr hrd

/-- **Commit with reads on a source term, the model side.** As `source_commit`: the run that
stands at a prefix goes on to a good end, or it performed reads only. -/
theorem source_commitR {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} (hwt : WT Γ ℓ e)
    (hrel : Rel Γ ℓ env δ t) (hc : SCommittedR Rd e)
    (hl : OpsLive (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) [])
    (hh : SHalts hd ob e env s)
    (hs : ∀ tr err s', ¬ SEval hd ob e env s tr (.err err s'))
    {tr : List (Event E)} {w : ρ × τ} (hp : SPrefix hd ob e env s tr w) :
    (∃ tr' d t' s', SVia hd ob e env s tr w tr' (.ok (d, t') s')) ∨
      ∀ ev ∈ tr, RdEv Rd ev := by
  rcases source_completesR ob hwt hrel hc hl hh hp with ⟨tr', o, hv⟩ | hrd
  · left
    cases o with
    | ok a s' => exact ⟨tr', a.1, a.2, s', hv⟩
    | err err s' => exact (hs _ err s' hv.seval).elim
  · exact Or.inr hrd

/-- **The discipline, with reads.** As `discipline`, for a term committed with reads (`Rd`).
Whenever the driver's run has performed the operations `tr` and stands in `w`, either that run
goes on to an end with the frame and the model's matching run, as in `discipline`, or every
operation of `tr` is in `Rd`, and then, if the driver leaves its state as it was on `Rd`
(`PureOn`), it stands with the handle it was given: a run stopped there changed nothing. -/
theorem disciplineR {τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) (ht : Total h₁) (ob₁ : τ₁ → D) (ob₂ : τ₂ → D)
    {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var} (hwt : WT Γ ℓ e) (hc : SCommittedR Rd e)
    {δ : Var → D} {env₁ : Env D τ₁} {env₂ : Env D τ₂} {t₁ : τ₁} {t₂ : τ₂}
    (hrel₁ : Rel Γ ℓ env₁ δ t₁) (hrel₂ : Rel Γ ℓ env₂ δ t₂) (hR : R t₁ t₂) {s : ρ}
    (hhalt : SHalts h₁ ob₁ e env₁ s) {tr : List (Event E)} {w : ρ × τ₁}
    (hp : SPrefix h₁ ob₁ e env₁ s tr w) :
    (∃ tr' o, SVia h₁ ob₁ e env₁ s tr w tr' o ∧
      ∀ d t₁' s', o = .ok (d, t₁') s' →
        Replay h₁ (tr ++ tr') t₁ t₁' ∧
        ∃ t₂', SEval h₂ ob₂ e env₂ s (tr ++ tr') (.ok (d, t₂') s') ∧ R t₁' t₂') ∨
    ((∀ ev ∈ tr, RdEv Rd ev) ∧ (PureOn Rd id h₁ → w.2 = t₁)) := by
  rcases source_completesR ob₁ hwt hrel₁ hc (opsLive_of_total (total_at _ ht) _ _ _) hhalt hp with
    ⟨tr', o, hv⟩ | hrd
  · refine Or.inl ⟨tr', o, hv, fun d t₁' s' ho => ?_⟩
    subst ho
    exact ⟨frame hwt hrel₁ hv.seval,
      representation_independence hh ob₁ ob₂ hwt hrel₁ hrel₂ hR hv.seval⟩
  · exact Or.inr ⟨hrd, fun hpure => sprefix_reads_state hpure hwt hrel₁ hp hrd⟩

end Source

end Composed
