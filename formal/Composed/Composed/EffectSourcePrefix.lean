import Composed.EffectCommit
import Composed.EffectSource

/-!
# Prefixes, waypoints and halting of source runs

`EffectCommit.lean` states commit on `Prog`: a logged prefix (`PrefixL`), the rest of the action
after it, and a halting hypothesis on the handled program. To state the same on terms of the
source calculus (`EffectSource.lean`) without naming the translation, this file gives the three
notions in the source semantics and relates each to its counterpart on the translation in the
world, for well-typed terms.

* `SPrefix hd ob e env s tr w`: a source run of `e` has performed the operations `tr`, the last
  just now, and stands in the world `w`: the workload state, and the handler state held by the
  handle the operation returned. `sprefix_iff`: for a well-typed term these are exactly the
  `PrefixL` of its translation.
* `SVia hd ob e env s tr w tr' o`: a source run that passes through that point, goes on to
  perform `tr'` and ends in `o`. It is a run with log `tr ++ tr'` (`SVia.seval`) through the
  prefix (`SVia.sprefix`). `world_of_sprefix`: every run of the rest of the translation, from
  `w`, is such a continuation. A source term has no residual term (a block's inner bindings go
  out of scope), so the continuation is a judgement and not a term.
* `SHalts hd ob e env s`: every source run is finite. `halts_of_shalts`: then the handled
  translation halts in the world. `shalts_of_noLoop`: a well-typed term without loops halts
  under a handler without loops.

`EffectSourceCommit.lean` uses them for the commit theorems on terms.
-/

namespace Composed

namespace Act

variable {σ τ ε α : Type}

/-- A program that halts on its part of the state halts in the whole. -/
theorem halts_zoom (L : Lens σ τ) {α : Type} {x : Act τ ε α} {t : τ} (hh : x.Halts t) :
    ∀ r : σ, L.get r = t → (zoom L x).Halts r := by
  induction hh with
  | step => intro r _; exact Halts.step
  | @bind _ _ x f s _ _ ihx ihf =>
    intro r hr
    subst hr
    refine Halts.bind (ihx r rfl) fun a r' hrun => ?_
    obtain ⟨o, ho, he⟩ := (run_zoom L x r _).1 hrun
    cases o with
    | err _ _ => cases he
    | ok a' s' =>
      cases he
      exact ihf a s' ho _ (L.get_set r s')
  | @loop _ _ k a s _ ih =>
    intro r hr
    have h := Act.halts_bind.1 (ih r hr)
    refine Halts.loop (Act.halts_bind.2 ⟨h.1, fun c r' hc => ?_⟩)
    cases c with
    | inl a' => exact h.2 (.inl a') r' hc
    | inr b => exact Halts.step

end Act

namespace Source

open Prog

variable {E : Type → Type} {ρ ε D τ : Type}

/-! ## Source prefixes -/

/-- `SPrefix hd ob e env s tr w`: a run of `e` from `env` and `s` has performed the operations
`tr`, the last of them just now and with a good result, and stands in `w`: its workload state,
and the handler state of the handle that operation returned. The rest of `e` has not run. -/
inductive SPrefix (hd : Handler E τ ε) (ob : τ → D) :
    Tm E ρ ε D → Env D τ → ρ → List (Event E) → ρ × τ → Prop where
  | op {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {r : β} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.ok r t')) :
      SPrefix hd ob (.op h' x c enc h ys k) env s [⟨c (obsArgs ob env ys), r⟩] (s, t')
  | opK {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {r : β} {tr : List (Event E)}
      {w : ρ × τ} (hh : env h = .hnd t) (hc : (hd β (c (obsArgs ob env ys))).Run t (.ok r t'))
      (hk : SPrefix hd ob k (upd (upd env h' (.hnd t')) x (.data (enc r))) s tr w) :
      SPrefix hd ob (.op h' x c enc h ys k) env s (⟨c (obsArgs ob env ys), r⟩ :: tr) w
  | act {x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ}
      {s s' : ρ} {d : D} {tr : List (Event E)} {w : ρ × τ}
      (ha : (a (obsArgs ob env ys)).Run s (.ok d s'))
      (hk : SPrefix hd ob k (upd env x (.data d)) s' tr w) :
      SPrefix hd ob (.act x a ys k) env s tr w
  | cp {y x : Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {tr : List (Event E)} {w : ρ × τ}
      (hk : SPrefix hd ob k (upd env y (env x)) s tr w) : SPrefix hd ob (.cp y x k) env s tr w
  | iteT {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {w : ρ × τ} (hp : p ((env x).obs ob) = true)
      (he : SPrefix hd ob e₁ env s tr w) : SPrefix hd ob (.ite p x e₁ e₂) env s tr w
  | iteF {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {w : ρ × τ} (hp : p ((env x).obs ob) = false)
      (he : SPrefix hd ob e₂ env s tr w) : SPrefix hd ob (.ite p x e₁ e₂) env s tr w
  | bndL {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ} {tr : List (Event E)}
      {w : ρ × τ} (h₁ : SPrefix hd ob e₁ env s tr w) : SPrefix hd ob (.bnd h' x e₁ e₂) env s tr w
  | bndR {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {d : D} {t' : τ}
      {tr₁ tr₂ : List (Event E)} {w : ρ × τ} (h₁ : SEval hd ob e₁ env s tr₁ (.ok (d, t') s'))
      (h₂ : SPrefix hd ob e₂ (upd (upd env h' (.hnd t')) x (.data d)) s' tr₂ w) :
      SPrefix hd ob (.bnd h' x e₁ e₂) env s (tr₁ ++ tr₂) w
  | iterL {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {w : ρ × τ} (hb : SPrefix hd ob body env s tr w) :
      SPrefix hd ob (.iter dec x h body) env s tr w
  | iterR {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {d a : D} {t' : τ} {tr₁ tr₂ : List (Event E)} {w : ρ × τ}
      (hb : SEval hd ob body env s tr₁ (.ok (d, t') s')) (hdec : dec d = .inl a)
      (hl : SPrefix hd ob (.iter dec x h body) (upd (upd env h (.hnd t')) x (.data a)) s' tr₂ w) :
      SPrefix hd ob (.iter dec x h body) env s (tr₁ ++ tr₂) w
  | forge {h : Var} {mk : List D → τ} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {w : ρ × τ}
      (hk : SPrefix hd ob k (upd env h (.hnd (mk (obsArgs ob env ys)))) s tr w) :
      SPrefix hd ob (.forge τ h mk ys k) env s tr w

/-! ## Source runs through a prefix -/

/-- What follows the first part of a block that ended in `o₁`: the second part, or nothing
after a failure. -/
inductive SThen (hd : Handler E τ ε) (ob : τ → D) (h' x : Var) (e₂ : Tm E ρ ε D)
    (env : Env D τ) : Out ρ ε (D × τ) → List (Event E) → Out ρ ε (D × τ) → Prop where
  | ok {d : D} {t' : τ} {s' : ρ} {tr : List (Event E)} {o : Out ρ ε (D × τ)}
      (h₂ : SEval hd ob e₂ (upd (upd env h' (.hnd t')) x (.data d)) s' tr o) :
      SThen hd ob h' x e₂ env (.ok (d, t') s') tr o
  | err {e : ε} {s' : ρ} : SThen hd ob h' x e₂ env (.err e s') [] (.err e s')

/-- What follows a round of a loop that ended in `o₁`: more rounds, the end, or nothing after a
failure. -/
inductive SRounds (hd : Handler E τ ε) (ob : τ → D) (dec : D → D ⊕ D) (x h : Var)
    (body : Tm E ρ ε D) (env : Env D τ) :
    Out ρ ε (D × τ) → List (Event E) → Out ρ ε (D × τ) → Prop where
  | again {d a : D} {t' : τ} {s' : ρ} {tr : List (Event E)} {o : Out ρ ε (D × τ)}
      (hdec : dec d = .inl a)
      (hl : SEval hd ob (.iter dec x h body) (upd (upd env h (.hnd t')) x (.data a)) s' tr o) :
      SRounds hd ob dec x h body env (.ok (d, t') s') tr o
  | done {d b : D} {t' : τ} {s' : ρ} (hdec : dec d = .inr b) :
      SRounds hd ob dec x h body env (.ok (d, t') s') [] (.ok (b, t') s')
  | err {e : ε} {s' : ρ} : SRounds hd ob dec x h body env (.err e s') [] (.err e s')

/-- `SVia hd ob e env s tr w tr' o`: a run of `e` from `env` and `s` performs `tr`, stands in `w`
just after the last operation of `tr` (as in `SPrefix`), then performs `tr'` and ends in `o`. It
is one run, with a waypoint: `tr'` and `o` are what happens to the run that reached `w`. -/
inductive SVia (hd : Handler E τ ε) (ob : τ → D) :
    Tm E ρ ε D → Env D τ → ρ → List (Event E) → ρ × τ → List (Event E) → Out ρ ε (D × τ) →
    Prop where
  | op {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {r : β} {tr' : List (Event E)}
      {o : Out ρ ε (D × τ)} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.ok r t'))
      (hk : SEval hd ob k (upd (upd env h' (.hnd t')) x (.data (enc r))) s tr' o) :
      SVia hd ob (.op h' x c enc h ys k) env s [⟨c (obsArgs ob env ys), r⟩] (s, t') tr' o
  | opK {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {r : β} {tr tr' : List (Event E)}
      {w : ρ × τ} {o : Out ρ ε (D × τ)} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.ok r t'))
      (hk : SVia hd ob k (upd (upd env h' (.hnd t')) x (.data (enc r))) s tr w tr' o) :
      SVia hd ob (.op h' x c enc h ys k) env s (⟨c (obsArgs ob env ys), r⟩ :: tr) w tr' o
  | act {x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ}
      {s s' : ρ} {d : D} {tr tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
      (ha : (a (obsArgs ob env ys)).Run s (.ok d s'))
      (hk : SVia hd ob k (upd env x (.data d)) s' tr w tr' o) :
      SVia hd ob (.act x a ys k) env s tr w tr' o
  | cp {y x : Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {tr tr' : List (Event E)}
      {w : ρ × τ} {o : Out ρ ε (D × τ)} (hk : SVia hd ob k (upd env y (env x)) s tr w tr' o) :
      SVia hd ob (.cp y x k) env s tr w tr' o
  | iteT {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
      (hp : p ((env x).obs ob) = true) (he : SVia hd ob e₁ env s tr w tr' o) :
      SVia hd ob (.ite p x e₁ e₂) env s tr w tr' o
  | iteF {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
      (hp : p ((env x).obs ob) = false) (he : SVia hd ob e₂ env s tr w tr' o) :
      SVia hd ob (.ite p x e₁ e₂) env s tr w tr' o
  | bndL {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ} {tr tr₁ tr₂ : List (Event E)}
      {w : ρ × τ} {o₁ o : Out ρ ε (D × τ)} (h₁ : SVia hd ob e₁ env s tr w tr₁ o₁)
      (h₂ : SThen hd ob h' x e₂ env o₁ tr₂ o) :
      SVia hd ob (.bnd h' x e₁ e₂) env s tr w (tr₁ ++ tr₂) o
  | bndR {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {d : D} {t' : τ}
      {tr₁ tr₂ tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
      (h₁ : SEval hd ob e₁ env s tr₁ (.ok (d, t') s'))
      (h₂ : SVia hd ob e₂ (upd (upd env h' (.hnd t')) x (.data d)) s' tr₂ w tr' o) :
      SVia hd ob (.bnd h' x e₁ e₂) env s (tr₁ ++ tr₂) w tr' o
  | iterL {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr tr₁ tr₂ : List (Event E)} {w : ρ × τ} {o₁ o : Out ρ ε (D × τ)}
      (hb : SVia hd ob body env s tr w tr₁ o₁) (hr : SRounds hd ob dec x h body env o₁ tr₂ o) :
      SVia hd ob (.iter dec x h body) env s tr w (tr₁ ++ tr₂) o
  | iterR {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {d a : D} {t' : τ} {tr₁ tr₂ tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
      (hb : SEval hd ob body env s tr₁ (.ok (d, t') s')) (hdec : dec d = .inl a)
      (hl : SVia hd ob (.iter dec x h body) (upd (upd env h (.hnd t')) x (.data a)) s' tr₂ w
        tr' o) :
      SVia hd ob (.iter dec x h body) env s (tr₁ ++ tr₂) w tr' o
  | forge {h : Var} {mk : List D → τ} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
      (hk : SVia hd ob k (upd env h (.hnd (mk (obsArgs ob env ys)))) s tr w tr' o) :
      SVia hd ob (.forge τ h mk ys k) env s tr w tr' o

/-- **A run through a prefix is a run**: its log is the prefix, then the rest. -/
theorem SVia.seval {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {env : Env D τ} {s : ρ}
    {tr tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
    (hv : SVia hd ob e env s tr w tr' o) : SEval hd ob e env s (tr ++ tr') o := by
  induction hv with
  | op hh hc hk => exact .opOk hh hc hk
  | opK hh hc _ ih => exact .opOk hh hc ih
  | act ha _ ih => exact .actOk ha ih
  | cp _ ih => exact .cp ih
  | iteT hp _ ih => exact .iteT hp ih
  | iteF hp _ ih => exact .iteF hp ih
  | bndL _ h₂ ih =>
    cases h₂ with
    | ok h₂ => rw [← List.append_assoc]; exact .bndOk ih h₂
    | err => rw [List.append_nil]; exact .bndErr ih
  | bndR h₁ _ ih => rw [List.append_assoc]; exact .bndOk h₁ ih
  | iterL _ hr ih =>
    cases hr with
    | again hdec hl => rw [← List.append_assoc]; exact .iterAgain ih hdec hl
    | done hdec => rw [List.append_nil]; exact .iterDone ih hdec
    | err => rw [List.append_nil]; exact .iterErr ih
  | iterR hb hdec _ ih => rw [List.append_assoc]; exact .iterAgain hb hdec ih
  | forge _ ih => exact .forge ih

/-- A run through a prefix passes through it. -/
theorem SVia.sprefix {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {env : Env D τ} {s : ρ}
    {tr tr' : List (Event E)} {w : ρ × τ} {o : Out ρ ε (D × τ)}
    (hv : SVia hd ob e env s tr w tr' o) : SPrefix hd ob e env s tr w := by
  induction hv with
  | op hh hc _ => exact .op hh hc
  | opK hh hc _ ih => exact .opK hh hc ih
  | act ha _ ih => exact .act ha ih
  | cp _ ih => exact .cp ih
  | iteT hp _ ih => exact .iteT hp ih
  | iteF hp _ ih => exact .iteF hp ih
  | bndL _ _ ih => exact .bndL ih
  | bndR h₁ _ ih => exact .bndR h₁ ih
  | iterL _ _ ih => exact .iterL ih
  | iterR hb hdec _ ih => exact .iterR hb hdec ih
  | forge _ ih => exact .forge ih

/-! ## Source prefixes are the prefixes of the translation -/

/-- A source prefix of a well-typed term is a prefix of its translation in the world, and every
run of what remains of the translation continues the source run. -/
theorem world_of_sprefix {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {env : Env D τ}
    {s : ρ} {tr : List (Event E)} {w : ρ × τ} (hp : SPrefix hd ob e env s tr w) :
    ∀ {Γ : List Var} {ℓ : Var} {δ : Var → D} {t : τ}, WT Γ ℓ e → Rel Γ ℓ env δ t →
      ∃ y, PrefixL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr w y ∧
        ∀ {tr' : List (Event E)} {O : Out (ρ × τ) ε D}, RunL (worldH ρ hd) y w tr' O →
          SVia hd ob e env s tr w tr' (src O) := by
  induction hp with
  | @op β h' x c enc h ys k env s t₀ t' r hh hc =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      have heq := hrel.args ob hys
      have hc' := hc
      rw [heq] at hc' ⊢
      refine ⟨_, .bindL (.op ((Act.run_zoom (Lens.snd ρ τ) _ (s, t₀) _).2 ⟨.ok r t', hc', rfl⟩)),
        fun hr => ?_⟩
      rcases runL_bind_iff.1 hr with ⟨a, w', tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w', h₁, rfl⟩
      · obtain ⟨rfl, hp⟩ := runL_act_iff.1 h₁
        rw [Act.run_pure] at hp
        cases hp
        have hv := SVia.op (s := s) hh hc
          (seval_of_world ob k hk ((hrel.hnd hh' t').data hx (enc r)) h₂)
        rw [heq] at hv
        exact hv
      · obtain ⟨-, hp⟩ := runL_act_iff.1 h₁
        rw [Act.run_pure] at hp
        cases hp
  | @opK β h' x c enc h ys k env s t₀ t' r tr w hh hc _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      obtain ⟨y, hy, hcont⟩ := ih hk ((hrel.hnd hh' t').data hx (enc r))
      have heq := hrel.args ob hys
      have hc' := hc
      rw [heq] at hc' ⊢
      refine ⟨y, .bindR (runL_wop hc') hy, fun hr => ?_⟩
      have hv := SVia.opK hh hc (hcont hr)
      rw [heq] at hv
      exact hv
  | @act x a ys k env s s' d tr w ha _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | act hys hx hk =>
      obtain ⟨y, hy, hcont⟩ := ih hk (hrel.data hx d)
      have ha' := ha
      rw [hrel.args ob hys] at ha'
      exact ⟨y, .bindR (runL_wact ha') hy, fun hr => .act ha (hcont hr)⟩
  | @cp y x k env s tr w _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | cpData hx hy hk =>
      obtain ⟨y', hy', hcont⟩ := ih (δ := upd δ y (δ x)) hk
        (by rw [hrel.2 x hx]; exact hrel.data hy _)
      exact ⟨y', hy', fun hr => .cp (hcont hr)⟩
    | cpHnd hy hk =>
      obtain ⟨y', hy', hcont⟩ := ih (δ := upd δ y (δ x)) hk (by
        rw [hrel.1]
        exact (hrel.hnd hy t).dcongr fun z hz => upd_other _ _ fun he => hy (he ▸ hz))
      exact ⟨y', hy', fun hr => .cp (hcont hr)⟩
  | @iteT p x e₁ e₂ env s tr w hp _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      obtain ⟨y, hy, hcont⟩ := ih h₁ hrel
      have hp' := hp
      rw [hrel.obs ob hx] at hp'
      refine ⟨y, ?_, fun hr => .iteT hp (hcont hr)⟩
      simp only [trans, hp', ite_true]
      exact hy
  | @iteF p x e₁ e₂ env s tr w hp _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      obtain ⟨y, hy, hcont⟩ := ih h₂ hrel
      have hp' := hp
      rw [hrel.obs ob hx] at hp'
      refine ⟨y, ?_, fun hr => .iteF hp (hcont hr)⟩
      simp only [trans, hp']
      exact hy
  | @bndL h' x e₁ e₂ env s tr w _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | bnd hw₁ hh' hx hw₂ =>
      obtain ⟨y, hy, hcont⟩ := ih hw₁ hrel
      refine ⟨_, .bindL hy, fun hr => ?_⟩
      rcases runL_bind_iff.1 hr with ⟨d, ⟨s', t'⟩, tr₁, tr₂, hr₁, hr₂, rfl⟩ | ⟨e, w', hr₁, rfl⟩
      · exact .bndL (hcont hr₁)
          (.ok (seval_of_world ob e₂ hw₂ ((hrel.hnd hh' t').data hx d) hr₂))
      · have hv := SVia.bndL (h' := h') (x := x) (e₂ := e₂) (hcont hr₁) .err
        rw [List.append_nil] at hv
        exact hv
  | @bndR h' x e₁ e₂ env s s' d t' tr₁ tr₂ w h₁ _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | bnd hw₁ hh' hx hw₂ =>
      obtain ⟨O₁, hO₁, he₁⟩ := world_of_seval h₁ hw₁ hrel
      obtain rfl := src_ok he₁
      obtain ⟨y, hy, hcont⟩ := ih hw₂ ((hrel.hnd hh' t').data hx d)
      exact ⟨y, .bindR hO₁ hy, fun hr => .bndR h₁ (hcont hr)⟩
  | @iterL dec x h body env s tr w _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      obtain ⟨y, hy, hcont⟩ := ih hb hrel
      rw [← upd_self δ x] at hy
      refine ⟨_, .loop (.bindL (.bindL hy)), fun {tr' O} hr => ?_⟩
      rcases runL_bind_iff.1 hr with ⟨r, w₁, tr₁, tr₂, hr₁, hr₂, rfl⟩ | ⟨e, w', hr₁, rfl⟩
      · rcases runL_bind_iff.1 hr₁ with ⟨d, ⟨s', t'⟩, tra, trb, hy₁, hg, rfl⟩ | ⟨e, w', _, he⟩
        · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv hg
          rw [Act.run_pure] at ho
          subst ho
          cases he
          rw [List.append_nil]
          cases hdec : dec d with
          | inl a =>
            rw [hdec] at hr₂
            have hr₂' : RunL (worldH ρ hd) (inWorld τ (trans (.iter dec x h body) (upd δ x a)))
                (s', t') tr₂ O := by
              simp only [trans, upd_upd, upd_same]
              exact hr₂
            exact .iterL (hcont hy₁) (.again hdec
              (seval_of_world ob _ (WT.iter hx hxl hb) (hrel.round hxl a t') hr₂'))
          | inr b =>
            rw [hdec] at hr₂
            obtain ⟨rfl, hp⟩ := runL_act_iff.1 hr₂
            rw [Act.run_pure] at hp
            subst hp
            exact .iterL (hcont hy₁) (.done hdec)
        · cases he
      · rcases runL_bind_iff.1 hr₁ with ⟨d, ⟨s', t'⟩, tra, trb, hy₁, hg, rfl⟩ | ⟨e', w'', hy₁, he⟩
        · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv hg
          rw [Act.run_pure] at ho
          subst ho
          cases he
        · cases he
          have hv := SVia.iterL (dec := dec) (x := x) (h := h) (hcont hy₁) .err
          rw [List.append_nil] at hv
          exact hv
  | @iterR dec x h body env s s' d a t' tr₁ tr₂ w hb hdec _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb' =>
      obtain ⟨O₁, hO₁, he₁⟩ := world_of_seval hb hb' hrel
      obtain rfl := src_ok he₁
      obtain ⟨y, hy, hcont⟩ := ih (WT.iter hx hxl hb') (hrel.round hxl a t')
      simp only [trans, upd_upd, upd_same] at hy
      rw [← upd_self δ x] at hO₁
      have h₁ := runL_round (dec := dec) (tb := fun a => trans body (upd δ x a)) hO₁
      rw [hdec] at h₁
      exact ⟨y, .loop (.bindR h₁ hy), fun hr => .iterR hb hdec (hcont hr)⟩
  | forge _ _ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt

/-- The prefixes of a translated loop are prefixes of the source loop. -/
theorem sprefix_of_loopPrefix {hd : Handler E τ ε} (ob : τ → D) {Γ : List Var} {ℓ x : Var}
    {dec : D → D ⊕ D} {body : Tm E ρ ε D} {δ : Var → D} (hxl : x ≠ ℓ) (hwb : WT Γ ℓ body)
    (ihb : ∀ {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} {tr : List (Event E)} {w : ρ × τ}
      {y : Prog E (ρ × τ) ε D}, Rel Γ ℓ env δ t →
      PrefixL (worldH ρ hd) (inWorld τ (trans body δ)) (s, t) tr w y →
      SPrefix hd ob body env s tr w)
    {a : D} {w₀ w : ρ × τ} {tr : List (Event E)}
    (hl : LoopPrefix (worldH ρ hd)
      (fun a => inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) a w₀ tr w) :
    ∀ {env : Env D τ}, Rel Γ ℓ env (upd δ x a) w₀.2 →
      SPrefix hd ob (.iter dec x ℓ body) env w₀.1 tr w := by
  induction hl with
  | @here a w₀ w tr y hk =>
    intro env hrel
    rcases prefixL_bind_inv hk with ⟨y₁, h₁, -⟩ | ⟨d, w', tr₁, tr₂, _, h₂, _⟩
    · exact .iterL (ihb hrel h₁)
    · exact (prefixL_act_false h₂).elim
  | @again a a' w₀ w' w tr₁ tr₂ hk _ ih =>
    intro env hrel
    rcases runL_round_inv hk with ⟨d, w'', h₁, he⟩ | ⟨e, w'', _, he⟩
    · simp only [Out.ok.injEq] at he
      obtain ⟨hdec, rfl⟩ := he
      have hrel' := hrel.round hxl a' w'.2
      rw [upd_upd] at hrel'
      exact .iterR (seval_of_world ob body hwb hrel h₁) hdec.symm (ih hrel')
    · cases he

/-- A prefix of the translation of a well-typed term is a source prefix. -/
theorem sprefix_of_world {hd : Handler E τ ε} (ob : τ → D) : ∀ (e : Tm E ρ ε D) {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} {tr : List (Event E)} {w : ρ × τ}
    {y : Prog E (ρ × τ) ε D}, WT Γ ℓ e → Rel Γ ℓ env δ t →
    PrefixL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr w y → SPrefix hd ob e env s tr w := by
  intro e
  induction e with
  | ret x h =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    exact (prefixL_act_false hp).elim
  | act x a ys k ih =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt with
    | act hys hx hk =>
      rcases prefixL_bind_inv hp with ⟨y₁, h₁, -⟩ | ⟨d, w', tr₁, tr₂, h₁, h₂, rfl⟩
      · exact (prefixL_act_false h₁).elim
      · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv h₁
        cases o with
        | err _ _ => cases he
        | ok d' s' =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .act ho (ih hk (hrel.data hx d) h₂)
  | op h' x c enc h ys k ih =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt with
    | op hys hh' hx hk =>
      rcases prefixL_bind_inv hp with ⟨y₁, h₁, -⟩ | ⟨r, w', tr₁, tr₂, h₁, h₂, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := prefixL_op_inv h₁
        obtain ⟨o, ho, he⟩ := (Act.run_zoom (Lens.snd ρ τ) _ (s, t) _).1 hb
        cases o with
        | err _ _ => cases he
        | ok b' t' =>
          cases he
          rw [← hrel.args ob hys] at ho ⊢
          exact .op hrel.1 ho
      · obtain ⟨o, ho, rfl, he⟩ := runL_wop_inv h₁
        cases o with
        | err _ _ => cases he
        | ok r' t' =>
          cases he
          rw [← hrel.args ob hys] at ho ⊢
          exact .opK hrel.1 ho (ih hk ((hrel.hnd hh' t').data hx (enc r)) h₂)
  | cp y' x k ih =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt with
    | cpData hx hy hk =>
      refine .cp (ih hk ?_ hp)
      rw [hrel.2 x hx]
      exact hrel.data hy _
    | cpHnd hy hk =>
      refine .cp (ih hk ?_ hp)
      rw [hrel.1]
      exact (hrel.hnd hy t).dcongr fun z hz => upd_other _ _ fun he => hy (he ▸ hz)
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt with
    | ite hx h₁ h₂ =>
      cases hpx : p (δ x) with
      | true =>
        simp only [trans, hpx, ite_true] at hp
        exact .iteT (by rw [hrel.obs ob hx]; exact hpx) (ih₁ h₁ hrel hp)
      | false =>
        simp only [trans, hpx] at hp
        exact .iteF (by rw [hrel.obs ob hx]; exact hpx) (ih₂ h₂ hrel hp)
  | bnd h' x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt with
    | bnd hw₁ hh' hx hw₂ =>
      rcases prefixL_bind_inv hp with ⟨y₁, h₁, -⟩ | ⟨d, ⟨s', t'⟩, tr₁, tr₂, hr₁, h₂, rfl⟩
      · exact .bndL (ih₁ hw₁ hrel h₁)
      · exact .bndR (seval_of_world ob e₁ hw₁ hrel hr₁)
          (ih₂ hw₂ ((hrel.hnd hh' t').data hx d) h₂)
  | iter dec x h body ih =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt with
    | iter hx hxl hb =>
      have hl := loopPrefix_of_prefixL (k := fun a =>
        inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) hp
      refine sprefix_of_loopPrefix ob hxl hb (fun hrel' hp' => ih hb hrel' hp') hl
        (w₀ := (s, t)) ?_
      rw [upd_self]
      exact hrel
  | forge τ' h mk ys k _ =>
    intro Γ ℓ δ env t s tr w y hwt hrel hp
    cases hwt

/-- **Source prefixes are the prefixes of the translation.** For a well-typed term whose live
handle holds `t`, a source run stands in `w` after the operations `tr` exactly when a logged run
of the translation in the world does. -/
theorem sprefix_iff {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s : ρ)
    (tr : List (Event E)) (w : ρ × τ) :
    SPrefix hd ob e env s tr w ↔
      ∃ y, PrefixL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr w y :=
  ⟨fun hp => let ⟨y, hy, _⟩ := world_of_sprefix hp hwt hrel; ⟨y, hy⟩,
   fun ⟨_, hy⟩ => sprefix_of_world ob e hwt hrel hy⟩

/-! ## Halting -/

/-- `SHalts hd ob e env s`: every run of `e` from `env` and `s` under `hd` is finite: its steps
and operations halt, and so does what follows each of their good results. A run may still end
in a failure or stop at a guard. -/
inductive SHalts (hd : Handler E τ ε) (ob : τ → D) : Tm E ρ ε D → Env D τ → ρ → Prop where
  | ret {x h : Var} {env : Env D τ} {s : ρ} : SHalts hd ob (.ret x h) env s
  | act {x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ}
      {s : ρ} (ha : (a (obsArgs ob env ys)).Halts s)
      (hk : ∀ d s', (a (obsArgs ob env ys)).Run s (.ok d s') →
        SHalts hd ob k (upd env x (.data d)) s') : SHalts hd ob (.act x a ys k) env s
  | op {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t : τ} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Halts t)
      (hk : ∀ r t', (hd β (c (obsArgs ob env ys))).Run t (.ok r t') →
        SHalts hd ob k (upd (upd env h' (.hnd t')) x (.data (enc r))) s) :
      SHalts hd ob (.op h' x c enc h ys k) env s
  | cp {y x : Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      (hk : SHalts hd ob k (upd env y (env x)) s) : SHalts hd ob (.cp y x k) env s
  | iteT {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      (hp : p ((env x).obs ob) = true) (he : SHalts hd ob e₁ env s) :
      SHalts hd ob (.ite p x e₁ e₂) env s
  | iteF {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      (hp : p ((env x).obs ob) = false) (he : SHalts hd ob e₂ env s) :
      SHalts hd ob (.ite p x e₁ e₂) env s
  | bnd {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ} (h₁ : SHalts hd ob e₁ env s)
      (h₂ : ∀ d t' s' tr, SEval hd ob e₁ env s tr (.ok (d, t') s') →
        SHalts hd ob e₂ (upd (upd env h' (.hnd t')) x (.data d)) s') :
      SHalts hd ob (.bnd h' x e₁ e₂) env s
  | iter {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      (hb : SHalts hd ob body env s)
      (hl : ∀ d t' s' tr a, SEval hd ob body env s tr (.ok (d, t') s') → dec d = .inl a →
        SHalts hd ob (.iter dec x h body) (upd (upd env h (.hnd t')) x (.data a)) s') :
      SHalts hd ob (.iter dec x h body) env s

/-- **A well-typed term that halts in the source semantics halts as a workload in the world.** -/
theorem halts_of_shalts {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {env : Env D τ}
    {s : ρ} (hh : SHalts hd ob e env s) :
    ∀ {Γ : List Var} {ℓ : Var} {δ : Var → D} {t : τ}, WT Γ ℓ e → Rel Γ ℓ env δ t →
      (handle (worldH ρ hd) (inWorld τ (trans e δ))).Halts (s, t) := by
  induction hh with
  | ret =>
    intro Γ ℓ δ t hwt hrel
    exact Act.halts_zoom _ Act.Halts.step _ rfl
  | @act x a ys k env s ha _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | act hys hx hk =>
      have heq := hrel.args ob hys
      refine Act.Halts.bind (Act.halts_zoom (Lens.fst ρ τ) (heq ▸ ha) (s, t) rfl)
        fun d w' hrun => ?_
      obtain ⟨o, ho, he⟩ := (Act.run_zoom (Lens.fst ρ τ) _ (s, t) _).1 hrun
      cases o with
      | err _ _ => cases he
      | ok d' s' =>
        cases he
        exact ih d s' (heq ▸ ho) hk (hrel.data hx d)
  | @op β h' x c enc h ys k env s t₀ hh hc _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      have heq := hrel.args ob hys
      refine Act.Halts.bind (Act.halts_zoom (Lens.snd ρ τ) (heq ▸ hc) (s, t₀) rfl)
        fun r w' hrun => ?_
      obtain ⟨o, ho, he⟩ := (Act.run_zoom (Lens.snd ρ τ) _ (s, t₀) _).1 hrun
      cases o with
      | err _ _ => cases he
      | ok r' t' =>
        cases he
        exact ih r t' (heq ▸ ho) hk ((hrel.hnd hh' t').data hx (enc r))
  | @cp y x k env s _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | cpData hx hy hk =>
      refine ih hk ?_
      rw [hrel.2 x hx]
      exact hrel.data hy _
    | cpHnd hy hk =>
      refine ih hk ?_
      rw [hrel.1]
      exact (hrel.hnd hy t).dcongr fun z hz => upd_other _ _ fun he => hy (he ▸ hz)
  | @iteT p x e₁ e₂ env s hp _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      rw [hrel.obs ob hx] at hp
      simp only [trans, hp, ite_true]
      exact ih h₁ hrel
  | @iteF p x e₁ e₂ env s hp _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      rw [hrel.obs ob hx] at hp
      simp only [trans, hp]
      exact ih h₂ hrel
  | @bnd h' x e₁ e₂ env s _ _ ih₁ ih₂ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | bnd hw₁ hh' hx hw₂ =>
      refine Act.Halts.bind (ih₁ hw₁ hrel) fun d w' hrun => ?_
      obtain ⟨tr, hr⟩ := (run_handle _ _ _ _).1 hrun
      exact ih₂ d w'.2 w'.1 tr (seval_of_world ob e₁ hw₁ hrel hr) hw₂
        ((hrel.hnd hh' w'.2).data hx d)
  | @iter dec x h body env s _ _ ihb ihl =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      have hb' := ihb hb hrel
      rw [← upd_self δ x] at hb'
      refine Act.Halts.loop (Act.Halts.bind
        (Act.Halts.bind hb' fun d w' _ => Act.halts_zoom _ Act.Halts.step _ rfl)
        fun r w' hrun => ?_)
      obtain ⟨tr, hr⟩ := (run_handle (worldH ρ hd)
        (inWorld τ (iterK dec (fun a => trans body (upd δ x a)) (δ x))) (s, t) _).1 hrun
      rcases runL_round_inv hr with ⟨d, w'', h₁, he⟩ | ⟨e, w'', _, he⟩
      · simp only [Out.ok.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [upd_self] at h₁
        cases hdec : dec d with
        | inl a =>
          have h := ihl d w'.2 w'.1 tr a (seval_of_world ob body hb hrel h₁) hdec
            (WT.iter hx hxl hb) (hrel.round hxl a w'.2)
          simp only [trans, upd_upd, upd_same] at h
          exact h
        | inr b => exact Act.Halts.step
      · cases he

/-- The term has no loop: no `iter`, and no loop in a step. -/
def SNoLoop : Tm E ρ ε D → Prop
  | .ret _ _ => True
  | .act _ a _ k => (∀ ds, (a ds).NoLoop) ∧ SNoLoop k
  | .op _ _ _ _ _ _ k => SNoLoop k
  | .cp _ _ k => SNoLoop k
  | .ite _ _ e₁ e₂ => SNoLoop e₁ ∧ SNoLoop e₂
  | .bnd _ _ e₁ e₂ => SNoLoop e₁ ∧ SNoLoop e₂
  | .iter _ _ _ _ => False
  | .forge _ _ _ _ k => SNoLoop k

/-- A well-typed term without loops halts under a handler without loops. -/
theorem shalts_of_noLoop {hd : Handler E τ ε} (ob : τ → D) (hn : ∀ β (c : E β), (hd β c).NoLoop)
    {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var} (hwt : WT Γ ℓ e) :
    SNoLoop e → ∀ {env : Env D τ} {δ : Var → D} {t : τ} (s : ρ), Rel Γ ℓ env δ t →
      SHalts hd ob e env s := by
  induction hwt with
  | ret _ => intro _ env δ t s _; exact .ret
  | act _ hx _ ih =>
    intro hl env δ t s hrel
    exact .act (Act.NoLoop.halts (hl.1 _) s) fun d s' _ => ih hl.2 s' (hrel.data hx d)
  | op _ hh' hx _ ih =>
    intro hl env δ t s hrel
    exact .op hrel.1 (Act.NoLoop.halts (hn _ _) t) fun r t' _ =>
      ih hl s ((hrel.hnd hh' t').data hx _)
  | @cpData Γ ℓ y x k hx hy _ ih =>
    intro hl env δ t s hrel
    exact .cp (ih hl (δ := upd δ y (δ x)) s (by rw [hrel.2 x hx]; exact hrel.data hy _))
  | @cpHnd Γ ℓ y k hy _ ih =>
    intro hl env δ t s hrel
    refine .cp (ih hl (δ := δ) (t := t) s ?_)
    rw [hrel.1]
    exact hrel.hnd hy t
  | @ite Γ ℓ x p e₁ e₂ _ _ _ ih₁ ih₂ =>
    intro hl env δ t s hrel
    cases hp : p ((env x).obs ob) with
    | true => exact .iteT hp (ih₁ hl.1 s hrel)
    | false => exact .iteF hp (ih₂ hl.2 s hrel)
  | bnd _ hh' hx _ ih₁ ih₂ =>
    intro hl env δ t s hrel
    exact .bnd (ih₁ hl.1 s hrel) fun d t' s' _ _ => ih₂ hl.2 s' ((hrel.hnd hh' t').data hx d)
  | iter _ _ _ _ => intro hl; exact hl.elim

end Source

end Composed
