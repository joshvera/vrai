import Composed.EffectSubst
import Composed.EffectSource

/-!
# Conservativity against a semantics that does not use `handle`

`EffectSubst.lean` states conservativity as `toSpec_isBehavior`, `handle_inline`,
`closed_handle` and `toSpec_inline`. Those are definitional unfoldings: both sides are built by
the same fold over `Prog` (`Prog.handle`), so they hold of any definition of `handle` whatever,
a wrong one included. This file states conservativity against `Source.SEval`
(`EffectSource.lean`), which is defined without `Prog`, `handle`, `Handler.at` or a world:
a big-step relation on terms of the linear let-normal calculus `Tm`, in which a handle is a
value in the environment and an operation applies the handler to the state that the handle
holds.

## What is proved

For `WT Γ ℓ e` and `Rel Γ ℓ env δ t` (the hypotheses of `Source.adequacy`):

* `Source.source_handle`: the outcomes of the source runs of `e` are exactly the outcomes, read
  through `src`, of the runs of `handle (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ))`
  from `(s, t)`. The left side is `SEval`; the right side is the `Act` that the checker runs.
  The theorem is `Source.adequacy` with the logs dropped, composed with `Prog.run_handle`. It
  adds no proof to `EffectSource.lean`; what this file adds is the statement on the checker's
  side of `run_handle`, the statement about failure states, the models, and the mutants.
* `Source.source_fail`: the handled translation fails in the world `(s', t')` iff a source run
  fails in `s'` and leaves the handler state `t'`. `SEval` ends a failing run in the workload
  state alone, and `src` forgets the handler's component of a failing outcome, so
  `source_handle` does not constrain it. `Source.SFail` is the source judgement for it: the
  state the failing operation left, or the state the live handle holds when a workload step
  fails. Its adequacy (`fail_adequacy`) is proved here, by induction on `SFail` one way and on
  the term the other, as for `Source.adequacy`. `sfail_iff_seval`: the failures of `SFail` are
  those of `SEval`.
* `Source.Conservative hd ob H`, `Source.ConservativeFail hd ob H`: the two statements, with
  `WT` and `Rel` as hypotheses and the term quantified, about an interpreter `H` in place of
  `handle (Handler.at (Lens.snd ρ τ) hd)`. `conservative_handle` and `conservativeFail_handle`
  are the two theorems above in that form. A mutant is refuted by `¬ Conservative ..` or
  `¬ ConservativeFail ..`.
* `EModel.ofSource`, `EModel.ofSource_step`: a model whose actions are source terms; a step of
  the bound model from `w` to `w'` is a source run of the labelled term from the handle `w.2`
  and workload state `w.1` that ends well with the handle `w'.2` and workload state `w'.1`.
* `EModel.ofSource_isBehavior`: the behaviours of `(ofSource ..).toSpec h I` are those that
  start in an initial world and whose every step is such a source run of some labelled term, or
  a stutter.
* `EModel.ofSource_errFree`: the bound model is free of errors at `w` iff no source run of a
  labelled term from `w` fails.

`Examples/ConservativeMutants.lean` has the mutants and two models through `ofSource`: one
with an infinite behaviour that never stutters (`tickModel_behaviour`), and `goModel` of
`EffectSubst.lean` re-expressed as a term, with the same behaviours (`goSource_isBehavior`).

## Mutants

Each is a wrong `handle` or a wrong placement of the handler, of the type of the original
(`Examples/ConservativeMutants.lean`).

| variant | what is wrong | verdict |
|---|---|---|
| `handle2` | an operation runs its handler twice | `handle2_refuted`: `¬ Conservative` |
| `handleReset` | every round of a loop restarts from the state before the loop | `handleReset_refuted`: `¬ Conservative` |
| `handleSwallow` | a failing operation is caught and the run continues with a default result | `handleSwallow_refuted`: `¬ Conservative` |
| `Handler.at (Lens.fst τ τ)` | the handler runs on the workload's component (`ρ = τ`) | `wrongLens_refuted`: `¬ Conservative` |
| `handleJunk` | a failing run overwrites the handler's state | passes `Conservative` (`handleJunk_conservative`); `handleJunk_refuted`: `¬ ConservativeFail` |
| `handleShape` | a loop whose round is not syntactically a `bind` runs its operations twice | **survives**: `handleShape_conservative`, `handleShape_conservativeFail` |

`WT` excludes none of the program shapes of the refutations. The definitional statement does
not separate the mutants from `handle`: `handle2_inline` is `Prog.handle_inline` with `handle2`
in place of `handle` and the matching `inline2`, and it has the same proof.

## Why `WT` is a hypothesis

`SEval` runs ill-typed terms too, and for those the statement is false: a term that restores an
old handle has a source run that no workload in the world has
(`Examples.NetSource.restore_not_adequate`). `WT` says the live handle is used linearly and is
not aliased by data. It is the counterpart of the product world, in which the workload cannot
name the handler's state; TLA+ `INSTANCE` has no such separation, which is why instantiation
does not distribute over `ENABLED` (`EModel.instance_enabled_not_distributive`).

## Scope

* **Models through `ofSource` only.** Both statements quantify over terms, so they constrain an
  interpreter on the programs `inWorld τ (trans e δ)` and on no other. An `EModel` whose action
  is not such a program is not covered, and `handleShape` is the witness: it is `handle` on
  every translation (`handleShape_trans`), passes both statements for every handler, and is
  wrong on `Prog.loop (fun _ => .op c) ()` (`handleShape_wrong`). A coverage theorem (every
  program of some fragment of `Prog` has the runs of some translation) is not proved and would
  not close this: it would compare runs under `handle`, the definition in question, and a
  variant that agrees with `handle` on the image of `trans` satisfies every statement about
  that image. The statement that covers every program is `Prog.run_handle`, against `RunL`:
  `handleShape` fails it (`handleShape_not_run_handle`). `RunL` is a relation on `Prog` with
  the handler applied at `op`; it is validated against `SEval` on translations only
  (`Source.adequacy`).
* **Big-step on `Tm`, not small-step on `Prog`.** The source side is the existing big-step
  `SEval`. A small-step semantics of `Prog` would reduce `op c` in state `s` by a run of
  `(h c).Run s`: it would name `Prog` and apply the handler at the redex exactly as `RunL`
  does, and would differ from `RunL` in the shape of the derivation only. `SEval` differs in
  what holds the handler's state (a value in an environment, not a component of the state).
* **Independent representation, same authors, shared step layer.** `SEval` has environments and
  handles as values where `handle` has a fold over `Prog` and a lens into a product state. The
  two were written by the same authors, and both use `Act.Run` for the step layer and for the
  handler's own program. A wrong `Act.Run`, a wrong `Act.zoom`, or a wrong handler is invisible
  here.
* **Failure states are compared by a second judgement.** `SFail` was written for this file and
  tracks the live handle as `WT` does. A `Spec` does not observe the state of a failing run
  (`Spec.ErrFree` asks whether one exists, `step` takes good outcomes), so `handleJunk` changes
  no behaviour and no verdict of a bound model; `source_fail` constrains it all the same.
* Handles live in the environment. The surface language keeps an interface value in a state
  field and an action loads and stores it (`let (net, r) = self.net.send(..)`); the load and
  the store are not modelled, and neither is the reading of the surface as terms of `Tm`.
* One live handle, first-order terms: the limits of `EffectSource.lean` apply.
* An action of `ofSource` returns no result: the datum its term returns is discarded
  (`Prog.discard`), as `EModel.acts` has type `Prog E ρ ε Unit`.
* A source run is finite. Divergence is on neither side of `source_handle`.
-/

namespace Composed

open Prog

namespace Source

variable {E : Type → Type} {ρ ε D τ : Type}

/-! ## Outcomes -/

/-- **Conservativity against the source semantics.** For a well-typed term, the outcomes of its
source runs (handler applied to the state a handle holds; no `Prog`, no `handle`) are exactly
the outcomes of the handled translation in the world, read through `src`. It is
`Source.adequacy` without the logs, composed with `Prog.run_handle`. -/
theorem source_handle {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s : ρ)
    (o : Out ρ ε (D × τ)) :
    (∃ tr, SEval hd ob e env s tr o) ↔
      ∃ O, (handle (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ))).Run (s, t) O ∧
        src O = o := by
  constructor
  · rintro ⟨tr, h⟩
    obtain ⟨O, hr, he⟩ := (adequacy ob hwt hrel s tr o).1 h
    exact ⟨O, run_of_runL hr, he⟩
  · rintro ⟨O, hr, he⟩
    obtain ⟨tr, htr⟩ := (run_handle _ _ _ _).1 hr
    exact ⟨tr, (adequacy ob hwt hrel s tr o).2 ⟨O, htr, he⟩⟩

/-- The statement of `source_handle`, with all its hypotheses, about an interpreter `H` of world
programs in place of `handle (Handler.at (Lens.snd ρ τ) hd)`. The mutants of
`Examples/ConservativeMutants.lean` are refuted or shown to pass as values of `H`. -/
def Conservative (hd : Handler E τ ε) (ob : τ → D)
    (H : Prog E (ρ × τ) ε D → Act (ρ × τ) ε D) : Prop :=
  ∀ (e : Tm E ρ ε D) (Γ : List Var) (ℓ : Var) (δ : Var → D) (env : Env D τ) (t : τ),
    WT Γ ℓ e → Rel Γ ℓ env δ t → ∀ (s : ρ) (o : Out ρ ε (D × τ)),
      ((∃ tr, SEval hd ob e env s tr o) ↔
        ∃ O, (H (inWorld τ (trans e δ))).Run (s, t) O ∧ src O = o)

/-- `handle` with the handler on the second component is conservative. -/
theorem conservative_handle (hd : Handler E τ ε) (ob : τ → D) :
    Conservative (ρ := ρ) hd ob (handle (Handler.at (Lens.snd ρ τ) hd)) :=
  fun _ _ _ _ _ _ hwt hrel s o => source_handle ob hwt hrel s o

/-! ## The handle a failing run leaves

`SEval` ends a failing run in `.err e s'`: the failure and the workload state. `src` forgets the
handler's component of a failing world outcome to match, so `source_handle` says nothing about
it. `SFail` is the source judgement for that component: the handler state that the failing
operation left, or, when a workload step fails, the state that the live handle holds. `SEval`
has no notion of the live handle (a term may hold several), so `SFail` carries the variable
`ℓ` and moves it as `WT` does: to the handle an `op` or a block binds, and to the target of a
copy of `ℓ`. -/

/-- `SFail hd ob ℓ e env s tr err s' t'`: with the live handle in `ℓ`, a run of `e` from `env`
and `s` performs `tr` and fails with `err` in the workload state `s'`, leaving the handler state
`t'`. Parts of the run that end well are runs of `SEval`. -/
inductive SFail (hd : Handler E τ ε) (ob : τ → D) :
    Var → Tm E ρ ε D → Env D τ → ρ → List (Event E) → ε → ρ → τ → Prop where
  | actErr {ℓ x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D}
      {env : Env D τ} {s s' : ρ} {err : ε} {t : τ}
      (ha : (a (obsArgs ob env ys)).Run s (.err err s')) (hl : env ℓ = .hnd t) :
      SFail hd ob ℓ (.act x a ys k) env s [] err s' t
  | actOk {ℓ x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D}
      {env : Env D τ} {s s₁ s' : ρ} {d : D} {tr : List (Event E)} {err : ε} {t' : τ}
      (ha : (a (obsArgs ob env ys)).Run s (.ok d s₁))
      (hk : SFail hd ob ℓ k (upd env x (.data d)) s₁ tr err s' t') :
      SFail hd ob ℓ (.act x a ys k) env s tr err s' t'
  | opErr {β : Type} {ℓ h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {err : ε} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.err err t')) :
      SFail hd ob ℓ (.op h' x c enc h ys k) env s [] err s t'
  | opOk {β : Type} {ℓ h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {t t₁ t' : τ} {r : β} {tr : List (Event E)}
      {err : ε} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.ok r t₁))
      (hk : SFail hd ob h' k (upd (upd env h' (.hnd t₁)) x (.data (enc r))) s tr err s' t') :
      SFail hd ob ℓ (.op h' x c enc h ys k) env s (⟨c (obsArgs ob env ys), r⟩ :: tr) err s' t'
  | cpLive {ℓ y : Var} {k : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {tr : List (Event E)}
      {err : ε} {t' : τ} (hk : SFail hd ob y k (upd env y (env ℓ)) s tr err s' t') :
      SFail hd ob ℓ (.cp y ℓ k) env s tr err s' t'
  | cpData {ℓ y x : Var} {k : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {tr : List (Event E)}
      {err : ε} {t' : τ} (hx : x ≠ ℓ) (hk : SFail hd ob ℓ k (upd env y (env x)) s tr err s' t') :
      SFail hd ob ℓ (.cp y x k) env s tr err s' t'
  | iteT {ℓ : Var} {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {tr : List (Event E)} {err : ε} {t' : τ} (hp : p ((env x).obs ob) = true)
      (he : SFail hd ob ℓ e₁ env s tr err s' t') :
      SFail hd ob ℓ (.ite p x e₁ e₂) env s tr err s' t'
  | iteF {ℓ : Var} {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {tr : List (Event E)} {err : ε} {t' : τ} (hp : p ((env x).obs ob) = false)
      (he : SFail hd ob ℓ e₂ env s tr err s' t') :
      SFail hd ob ℓ (.ite p x e₁ e₂) env s tr err s' t'
  | bndL {ℓ h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {tr : List (Event E)}
      {err : ε} {t' : τ} (h₁ : SFail hd ob ℓ e₁ env s tr err s' t') :
      SFail hd ob ℓ (.bnd h' x e₁ e₂) env s tr err s' t'
  | bndR {ℓ h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s₁ s' : ρ} {d : D}
      {t₁ t' : τ} {tr₁ tr₂ : List (Event E)} {err : ε}
      (h₁ : SEval hd ob e₁ env s tr₁ (.ok (d, t₁) s₁))
      (h₂ : SFail hd ob h' e₂ (upd (upd env h' (.hnd t₁)) x (.data d)) s₁ tr₂ err s' t') :
      SFail hd ob ℓ (.bnd h' x e₁ e₂) env s (tr₁ ++ tr₂) err s' t'
  | iterL {ℓ : Var} {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ}
      {s s' : ρ} {tr : List (Event E)} {err : ε} {t' : τ}
      (hb : SFail hd ob ℓ body env s tr err s' t') :
      SFail hd ob ℓ (.iter dec x h body) env s tr err s' t'
  | iterR {ℓ : Var} {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ}
      {s s₁ s' : ρ} {d a : D} {t₁ t' : τ} {tr₁ tr₂ : List (Event E)} {err : ε}
      (hb : SEval hd ob body env s tr₁ (.ok (d, t₁) s₁)) (hdec : dec d = .inl a)
      (hl : SFail hd ob h (.iter dec x h body) (upd (upd env h (.hnd t₁)) x (.data a)) s₁ tr₂
        err s' t') :
      SFail hd ob ℓ (.iter dec x h body) env s (tr₁ ++ tr₂) err s' t'

/-- Failing source runs, with the handle they leave, are failing world runs of the
translation. -/
theorem world_of_sfail {hd : Handler E τ ε} {ob : τ → D} {ℓ : Var} {e : Tm E ρ ε D}
    {env : Env D τ} {s s' : ρ} {tr : List (Event E)} {err : ε} {t' : τ}
    (hs : SFail hd ob ℓ e env s tr err s' t') :
    ∀ {Γ : List Var} {δ : Var → D} {t : τ}, WT Γ ℓ e → Rel Γ ℓ env δ t →
      RunL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr (.err err (s', t')) := by
  induction hs with
  | @actErr ℓ x a ys k env s s' err t₀ ha hl =>
    intro Γ δ t hwt hrel
    cases hwt with
    | act hys hx hk =>
      obtain rfl := hrel.live hl
      rw [hrel.args ob hys] at ha
      exact RunL.bindErr (runL_wact ha)
  | @actOk ℓ x a ys k env s s₁ s' d tr err t' ha _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | act hys hx hk =>
      rw [hrel.args ob hys] at ha
      exact RunL.bindOk (runL_wact ha) (ih hk (hrel.data hx d))
  | @opErr β ℓ h' x c enc h ys k env s t₀ t' err hh hc =>
    intro Γ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      rw [hrel.args ob hys] at hc
      exact RunL.bindErr (runL_wop hc)
  | @opOk β ℓ h' x c enc h ys k env s s' t₀ t₁ t' r tr err hh hc _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      have hO := ih hk ((hrel.hnd hh' t₁).data hx (enc r))
      rw [hrel.args ob hys] at hc ⊢
      exact RunL.bindOk (runL_wop hc) hO
  | @cpLive ℓ y k env s s' tr err t' _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | cpData hx hy hk => exact absurd hx hrel.notin
    | cpHnd hy hk =>
      refine ih hk ?_
      rw [hrel.1]
      exact (hrel.hnd hy t).dcongr fun z hz => upd_other _ _ fun he => hy (he ▸ hz)
  | @cpData ℓ y x k env s s' tr err t' hxl _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | cpData hx hy hk =>
      refine ih hk ?_
      rw [hrel.2 x hx]
      exact hrel.data hy _
    | cpHnd hy hk => exact absurd rfl hxl
  | @iteT ℓ p x e₁ e₂ env s s' tr err t' hp _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      rw [hrel.obs ob hx] at hp
      have hO := ih h₁ hrel
      simp only [trans, hp, ite_true]
      exact hO
  | @iteF ℓ p x e₁ e₂ env s s' tr err t' hp _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      rw [hrel.obs ob hx] at hp
      have hO := ih h₂ hrel
      simp only [trans, hp]
      exact hO
  | @bndL ℓ h' x e₁ e₂ env s s' tr err t' _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | bnd h₁ hh' hx h₂ => exact RunL.bindErr (ih h₁ hrel)
  | @bndR ℓ h' x e₁ e₂ env s s₁ s' d t₁ t' tr₁ tr₂ err hs₁ _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | bnd h₁ hh' hx h₂ =>
      exact RunL.bindOk ((adequacy_ok ob h₁ hrel s s₁ tr₁ d t₁).1 hs₁)
        (ih h₂ ((hrel.hnd hh' t₁).data hx d))
  | @iterL ℓ dec x h body env s s' tr err t' _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      have hO := ih hb hrel
      rw [← upd_self δ x] at hO
      exact RunL.loop (RunL.bindErr (RunL.bindErr hO))
  | @iterR ℓ dec x h body env s s₁ s' d a t₁ t' tr₁ tr₂ err hsb hdec _ ih =>
    intro Γ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      have hO₁ := (adequacy_ok ob hb hrel s s₁ tr₁ d t₁).1 hsb
      have hO := ih (WT.iter hx hxl hb) (hrel.round hxl a t₁)
      simp only [trans, upd_upd, upd_same] at hO
      rw [← upd_self δ x] at hO₁
      have h₁ := runL_round (dec := dec) (tb := fun a => trans body (upd δ x a)) hO₁
      rw [hdec] at h₁
      exact RunL.loop (RunL.bindOk h₁ hO)

/-- The failing rounds of a translated loop are failing rounds of the source loop. -/
theorem sfail_of_loopRun {hd : Handler E τ ε} (ob : τ → D) {Γ : List Var} {ℓ x : Var}
    {dec : D → D ⊕ D} {body : Tm E ρ ε D} {δ : Var → D} (hxl : x ≠ ℓ) (hb : WT Γ ℓ body)
    (ihb : ∀ {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} {tr : List (Event E)} {err : ε}
      {s' : ρ} {t' : τ}, Rel Γ ℓ env δ t →
      RunL (worldH ρ hd) (inWorld τ (trans body δ)) (s, t) tr (.err err (s', t')) →
      SFail hd ob ℓ body env s tr err s' t')
    {a : D} {w : ρ × τ} {tr : List (Event E)} {O : Out (ρ × τ) ε D}
    (hl : LoopRun (worldH ρ hd)
      (fun a => inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) a w tr O) :
    ∀ {env : Env D τ} {err : ε} {s' : ρ} {t' : τ}, O = .err err (s', t') →
      Rel Γ ℓ env (upd δ x a) w.2 → SFail hd ob ℓ (.iter dec x ℓ body) env w.1 tr err s' t' := by
  induction hl with
  | @again a a' w w' tr₁ tr₂ O hk _ ih =>
    intro env err s' t' hO hrel
    rcases runL_round_inv hk with ⟨d, w'', h₁, he⟩ | ⟨e, w'', _, he⟩
    · simp only [Out.ok.injEq] at he
      obtain ⟨hdec, rfl⟩ := he
      have hrel' := hrel.round hxl a' w'.2
      rw [upd_upd] at hrel'
      exact .iterR ((adequacy_ok ob hb hrel w.1 w'.1 tr₁ d w'.2).2 h₁) hdec.symm (ih hO hrel')
    · cases he
  | @done a b w w' tr hk =>
    intro env err s' t' hO hrel
    cases hO
  | @err a e w w' tr hk =>
    intro env err s' t' hO hrel
    cases hO
    rcases runL_round_inv hk with ⟨d, w'', _, he⟩ | ⟨e', w'', h₁, he⟩
    · cases he
    · cases he
      exact .iterL (ihb hrel h₁)

/-- Failing world runs of the translation are failing source runs that leave the handler's
component of the world. -/
theorem sfail_of_world {hd : Handler E τ ε} (ob : τ → D) : ∀ (e : Tm E ρ ε D) {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} {tr : List (Event E)} {err : ε}
    {s' : ρ} {t' : τ}, WT Γ ℓ e → Rel Γ ℓ env δ t →
    RunL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr (.err err (s', t')) →
    SFail hd ob ℓ e env s tr err s' t' := by
  intro e
  induction e with
  | ret x h =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | ret hx =>
      obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv hr
      rw [Act.run_pure] at ho
      subst ho
      cases he
  | act x a ys k ih =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | act hys hx hk =>
      rcases runL_bind_iff.1 hr with ⟨d, w', tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w', h₁, he⟩
      · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv h₁
        cases o with
        | err _ _ => cases he
        | ok d' s₁ =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .actOk ho (ih hk (hrel.data hx d) h₂)
      · cases he
        obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv h₁
        cases o with
        | ok _ _ => cases he
        | err e' s₁ =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .actErr ho hrel.1
  | op h' x c enc h ys k ih =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | op hys hh' hx hk =>
      rcases runL_bind_iff.1 hr with ⟨r, w', tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w', h₁, he⟩
      · obtain ⟨o, ho, rfl, he⟩ := runL_wop_inv h₁
        cases o with
        | err _ _ => cases he
        | ok r' t₁ =>
          cases he
          rw [← hrel.args ob hys] at ho ⊢
          exact .opOk hrel.1 ho (ih hk ((hrel.hnd hh' t₁).data hx (enc r)) h₂)
      · cases he
        obtain ⟨o, ho, rfl, he⟩ := runL_wop_inv h₁
        cases o with
        | ok _ _ => cases he
        | err e' t₁ =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .opErr hrel.1 ho
  | cp y x k ih =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | cpData hx hy hk =>
      refine .cpData (fun h => hrel.notin (h ▸ hx)) (ih hk ?_ hr)
      rw [hrel.2 x hx]
      exact hrel.data hy _
    | cpHnd hy hk =>
      refine .cpLive (ih hk ?_ hr)
      rw [hrel.1]
      exact (hrel.hnd hy t).dcongr fun z hz => upd_other _ _ fun he => hy (he ▸ hz)
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | ite hx h₁ h₂ =>
      cases hp : p (δ x) with
      | true =>
        simp only [trans, hp, ite_true] at hr
        exact .iteT (by rw [hrel.obs ob hx]; exact hp) (ih₁ h₁ hrel hr)
      | false =>
        simp only [trans, hp] at hr
        exact .iteF (by rw [hrel.obs ob hx]; exact hp) (ih₂ h₂ hrel hr)
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | bnd h₁ hh' hx h₂ =>
      rcases runL_bind_iff.1 hr with ⟨d, ⟨s₁, t₁⟩, tr₁, tr₂, hr₁, hr₂, rfl⟩ | ⟨e, w', hr₁, he⟩
      · exact .bndR ((adequacy_ok ob h₁ hrel s s₁ tr₁ d t₁).2 hr₁)
          (ih₂ h₂ ((hrel.hnd hh' t₁).data hx d) hr₂)
      · cases he
        exact .bndL (ih₁ h₁ hrel hr₁)
  | iter dec x h body ih =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt with
    | iter hx hxl hb =>
      have hl := loopRun_of_runL (k := fun a =>
        inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) hr
      refine sfail_of_loopRun ob hxl hb (fun hrel' hr' => ih hb hrel' hr') hl (w := (s, t)) rfl ?_
      rw [upd_self]
      exact hrel
  | forge τ' h mk ys k _ =>
    intro Γ ℓ δ env t s tr err s' t' hwt hrel hr
    cases hwt

/-- **Adequacy for the handle a failure leaves.** For a well-typed term, the failing source runs
that leave the handler state `t'` are exactly the logged runs of the translation that fail in
the world `(s', t')`, with the same log. -/
theorem fail_adequacy {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t)
    (s s' : ρ) (tr : List (Event E)) (err : ε) (t' : τ) :
    SFail hd ob ℓ e env s tr err s' t' ↔
      RunL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr (.err err (s', t')) :=
  ⟨fun hs => world_of_sfail hs hwt hrel, sfail_of_world ob e hwt hrel⟩

/-- `SFail` refines the failures of `SEval`: for a well-typed term, a source run fails iff it
fails leaving some handler state. -/
theorem sfail_iff_seval {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t)
    (s s' : ρ) (tr : List (Event E)) (err : ε) :
    (∃ t', SFail hd ob ℓ e env s tr err s' t') ↔ SEval hd ob e env s tr (.err err s') := by
  rw [adequacy_err ob hwt hrel]
  exact exists_congr fun t' => fail_adequacy ob hwt hrel s s' tr err t'

/-- **Conservativity for the failure state.** For a well-typed term, the handled translation
fails in the world `(s', t')` iff a source run fails in `s'` and leaves the handler state
`t'`. -/
theorem source_fail {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s s' : ρ)
    (err : ε) (t' : τ) :
    (∃ tr, SFail hd ob ℓ e env s tr err s' t') ↔
      (handle (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ))).Run (s, t)
        (.err err (s', t')) := by
  rw [run_handle]
  exact exists_congr fun tr => fail_adequacy ob hwt hrel s s' tr err t'

/-- The statement of `source_fail`, with all its hypotheses, about an interpreter `H` of world
programs in place of `handle (Handler.at (Lens.snd ρ τ) hd)`. -/
def ConservativeFail (hd : Handler E τ ε) (ob : τ → D)
    (H : Prog E (ρ × τ) ε D → Act (ρ × τ) ε D) : Prop :=
  ∀ (e : Tm E ρ ε D) (Γ : List Var) (ℓ : Var) (δ : Var → D) (env : Env D τ) (t : τ),
    WT Γ ℓ e → Rel Γ ℓ env δ t → ∀ (s s' : ρ) (err : ε) (t' : τ),
      ((∃ tr, SFail hd ob ℓ e env s tr err s' t') ↔
        (H (inWorld τ (trans e δ))).Run (s, t) (.err err (s', t')))

/-- `handle` with the handler on the second component is conservative for the failure state. -/
theorem conservativeFail_handle (hd : Handler E τ ε) (ob : τ → D) :
    ConservativeFail (ρ := ρ) hd ob (handle (Handler.at (Lens.snd ρ τ) hd)) :=
  fun _ _ _ _ _ _ hwt hrel s s' err t' => source_fail ob hwt hrel s s' err t'

/-! ## Actions of a model -/

/-- A workload's `pure` in the world. -/
theorem run_world_pure {α : Type} (a : α) (w : ρ × τ) (o : Out (ρ × τ) ε α) :
    (Act.zoom (Lens.fst ρ τ) (Act.pure a)).Run w o ↔ o = .ok a w :=
  (Act.run_zoom_pure _ _ _ _).trans Act.run_pure

/-- Good runs of an action in the world are the good runs of its term's translation. -/
theorem runL_discard_world_ok {hd : Handler E τ ε} {α : Type} {x : Prog E ρ ε α}
    {w w' : ρ × τ} {tr : List (Event E)} :
    RunL (worldH ρ hd) (inWorld τ (Prog.discard x)) w tr (.ok () w') ↔
      ∃ a, RunL (worldH ρ hd) (inWorld τ x) w tr (.ok a w') :=
  runL_bind_unit_ok (run_world_pure ())

/-- Failing runs of an action in the world are the failing runs of its term's translation. -/
theorem runL_discard_world_err {hd : Handler E τ ε} {α : Type} {x : Prog E ρ ε α}
    {w w' : ρ × τ} {tr : List (Event E)} {err : ε} :
    RunL (worldH ρ hd) (inWorld τ (Prog.discard x)) w tr (.err err w') ↔
      RunL (worldH ρ hd) (inWorld τ x) w tr (.err err w') :=
  runL_bind_unit_err (run_world_pure ())

end Source

namespace EModel

open Source
open TypedTLA (Behavior NextOrStutter)

variable {E : Type → Type} {ρ ε D τ Lab : Type}

/-- A model whose actions are source terms, read from the data environment `δ`. The datum a
term returns is discarded. -/
def ofSource (init : ρ → Prop) (labels : List Lab) (e : Lab → Tm E ρ ε D) (δ : Var → D) :
    EModel E ρ ε Lab where
  init := init
  labels := labels
  acts l := Prog.discard (trans (e l) δ)

/-- **A bound step is a good source run.** With the live handle `ℓ` holding the handler's
component of the world, the bound action `l` steps from `w` to `w'` iff the term `e l` has a
source run from the workload state `w.1` that returns the handle `w'.2` and ends in `w'.1`. -/
theorem ofSource_step {init : ρ → Prop} {labels : List Lab} {e : Lab → Tm E ρ ε D}
    {δ : Var → D} {Γ : List Var} {ℓ : Var} (hl : ℓ ∉ Γ) (hwt : ∀ l, WT Γ ℓ (e l))
    (h : Handler E τ ε) (ob : τ → D) (l : Lab) (w w' : ρ × τ) :
    (ofSource init labels e δ).step h l w w' ↔
      ∃ tr d, SEval h ob (e l) (initEnv δ ℓ w.2) w.1 tr (.ok (d, w'.2) w'.1) := by
  simp only [step, bound, toTransition_handle]
  constructor
  · rintro ⟨⟨⟩, tr, hr⟩
    obtain ⟨d, hd⟩ := runL_discard_world_ok.1 hr
    exact ⟨tr, d, (adequacy_ok ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _ _).2 hd⟩
  · rintro ⟨tr, d, hs⟩
    exact ⟨(), tr, runL_discard_world_ok.2
      ⟨d, (adequacy_ok ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _ _).1 hs⟩⟩

/-- **Conservativity for behaviours, against the source semantics.** The behaviours of the
bound model are exactly those that start in an initial world and whose every step is a good
source run of some labelled term, from the handle and workload state of the world before to
those of the world after, or a stutter. -/
theorem ofSource_isBehavior {init : ρ → Prop} {labels : List Lab} {e : Lab → Tm E ρ ε D}
    {δ : Var → D} {Γ : List Var} {ℓ : Var} (hl : ℓ ∉ Γ) (hwt : ∀ l, WT Γ ℓ (e l))
    (h : Handler E τ ε) (ob : τ → D) (I : τ → Prop) (b : Behavior (ρ × τ)) :
    ((ofSource init labels e δ).toSpec h I).IsBehavior b ↔ (init (b 0).1 ∧ I (b 0).2) ∧
      ∀ k, (∃ l ∈ labels, ∃ tr d, SEval h ob (e l) (initEnv δ ℓ (b k).2) (b k).1 tr
        (.ok (d, (b (k + 1)).2) (b (k + 1)).1)) ∨ b (k + 1) = b k := by
  simp only [Spec.IsBehavior, NextOrStutter, toSpec_next, ofSource_step hl hwt h ob]
  rfl

/-- **Errors, against the source semantics.** The bound model cannot fail at `w` iff no source
run of a labelled term fails from the handle `w.2` and the workload state `w.1`. -/
theorem ofSource_errFree {init : ρ → Prop} {labels : List Lab} {e : Lab → Tm E ρ ε D}
    {δ : Var → D} {Γ : List Var} {ℓ : Var} (hl : ℓ ∉ Γ) (hwt : ∀ l, WT Γ ℓ (e l))
    (h : Handler E τ ε) (ob : τ → D) (I : τ → Prop) (w : ρ × τ) :
    ((ofSource init labels e δ).toSpec h I).ErrFree w ↔
      ∀ l ∈ labels, ∀ tr err s', ¬ SEval h ob (e l) (initEnv δ ℓ w.2) w.1 tr (.err err s') := by
  rw [toSpec_errFree]
  constructor
  · intro hf l hm tr err s' hs
    obtain ⟨t', hr⟩ := (adequacy_err ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _).1 hs
    exact hf l hm tr err (s', t') (runL_discard_world_err.2 hr)
  · intro hf l hm tr err w' hr
    exact hf l hm tr err w'.1 ((adequacy_err ob (hwt l) (rel_initEnv δ w.2 hl) _ _ _ _).2
      ⟨w'.2, runL_discard_world_err.1 hr⟩)

end EModel

end Composed
