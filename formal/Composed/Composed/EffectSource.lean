import Composed.EffectFrame

/-!
# A linear source calculus for interface values, and its adequacy

`Prog` has no first-class handler values: a workload over `ρ` is placed in the world `ρ × τ`
(`inWorld`), and the frame, opacity and the driver theorem hold because the workload cannot name
the handler's state. The surface language is different: an interface value is an ordinary value
that an action binds, passes and puts back (`let (net, r) = self.net.send(..)`), and two rules of
the front end, **opacity** and **linearity**, are what make the reading as a `Prog` in a world
correct. This file states those rules on a small calculus in which interface values are
values that a term binds and passes explicitly (not stored, not made from data), and proves
that the rules are sufficient and that each is necessary.

## The calculus

`Tm E ρ ε D`, over a signature `E`, a workload state `ρ`, failures `ε` and data values `D`.
Variables are numbers; an environment maps each to a run-time value `Val D τ`, a datum or a
**handle**, which is the handler's state `τ` itself. Handles live in the environment, not in the
world.

| term | reading |
|---|---|
| `ret x h` | return the datum `x` and the handle `h` |
| `act x a ys k` | `let x = a(ys); k`: a step-layer program over `ρ`, reading `ys` |
| `op h' x c enc h ys k` | `let (h', x) = h.c(ys); k`: run the handler on the state held by `h` |
| `cp y x k` | `let y = x; k`: alias any value, a handle included |
| `ite p x e₁ e₂` | branch on `x` |
| `bnd h' x e₁ e₂` | `let (h', x) = { e₁ }; e₂`: a block, or the body of a first-order procedure |
| `iter dec x h body` | loop: `body` returns `(d, h)`; `dec d` goes round with a new `x`, or ends |
| `forge τ' h mk ys k` | `let h = mk(ys); k`: construct a handle of the representation `τ'` |

The syntax is untyped, and it can misuse a handle. `cp` duplicates one; an old variable still
holds the old handler state after an `op`, so a term can use or return it again; a term can
return a handle other than the newest, dropping that one; `forge` makes a handle out of data.
Every place that reads data (`ys`, the
`x` of `ite` and `ret`) is a generic data primitive, and applied to a handle it sees the
representation through `ob : τ → D` (a serialiser, a hash, a structural comparison): `SEval` is
parametrised by `ob`, so inspection is expressible and its result depends on `τ`.

`SEval hd ob e env s tr o` is the big-step logged semantics: from the environment `env` and
workload state `s`, the term performs the operations `tr` and ends in `o : Out ρ ε (D × τ)`, a
datum, the returned handle and the workload state, or a failure and the workload state.

`WT Γ ℓ e` is the type system: `Γ` lists the data variables and `ℓ` is the one live handle.
An `op` or a handle `cp` consumes `ℓ` and binds the next live handle; `ret` and `iter` take `ℓ`;
every data position takes a variable of `Γ`; `forge` has no rule. So a handle is used exactly
once on each path and only by an `op`, a move or the final `ret`, and the only handles are the
one the term was given and those its operations returned.

`trans e δ : Prog E ρ ε D` erases handles: `δ` is the data environment, an `op` is `Prog.op`,
a move is nothing. (`forge` is erased as well; no theorem is about the translation of an
ill-typed term.)

## What is proved

For `WT Γ ℓ e` and `Rel Γ ℓ env δ t` (the environment holds `t` at `ℓ` and `δ`'s data on `Γ`):

* `adequacy`, `adequacy_ok`, `adequacy_err`: the source runs are exactly the logged runs of
  `inWorld τ (trans e δ)` under `Handler.at (Lens.snd ρ τ) hd` from `(s, t)`, with the same log.
  A good run ends in `(d, t')` and `s'` iff the world run ends in `.ok d (s', t')`; a failing run
  ends in `.err e s'` iff the world run ends in `.err e (s', t')` for some `t'` (a source failure
  carries no handle).
* `frame`: the handle a good run returns is the initial one after the logged operations, in
  order (`Replay`), so a run that logs nothing returns it unchanged (`frame_nil`). It follows from
  `Prog.frame_runL` (`EffectFrame.lean`), which holds of every `Framed` world program, and every
  workload in a world is one (`Prog.framed_inWorld`, by `Act.run_zoom`).
* `representation_independence`: handlers related by `HSim R` give matching good runs: same log,
  datum and workload state, `R`-related final handles, for any two observation functions. It is
  `adequacy_ok`, `Prog.runL_sim`, `Prog.psim_world` and `Prog.hsim_world`. `obs_irrelevant` is
  the case of one handler.
* `source_sound`: a `Prog.wlp` proved against a specification holds of every source run under
  every refining handler (`adequacy`, `Prog.soundness`).

`Examples/NetSource.lean` has the necessity of the rules: an ill-typed term that inspects a
handle and breaks representation independence (`peek`), one that constructs a handle
(`forgeEmpty`) and one that restores an old handle (`restore`); the last two have runs no
workload in the world has.

The commit rule on terms, source prefixes and the statement that joins the three rules
(`discipline`) are in `EffectSourcePrefix.lean` and `EffectSourceCommit.lean`.
`Examples/NetTerms.lean` has `pass` and `deliver` as terms and a term over two interfaces.

## Limits

* **One instance.** A typing context has one live handle, as the surface has one field per
  interface. Two interfaces are one handle over the sum signature and the product state
  (`Handler.sum`, `Handler.hsim_pair`; `Examples/NetTerms.lean`, `deliverLogS`). Two fields,
  each linear on its own, need a context of handles and a world with one component each; that
  and per-key instances are not proved.
* **Explicit handle passing, not first-class handles.** A handle can be bound, aliased, passed
  through a block and returned. It cannot be stored in `ρ` or inside a datum; `forge` is the
  only form that makes one, and it is ill typed.
* **First-order.** `bnd` is a block; a first-order procedure is a block whose handle parameter is
  renamed by `cp`. There are no handle-valued closures, containers or pairs.
* **No shadowing of data by a handle.** A variable that binds a handle (`h'`, the `y` of a handle
  `cp`) must not be in `Γ`; it may be the old `ℓ`. This removes a context operation and loses no
  program up to renaming.
* A loop carries one datum and the handle. Other variables of the body are local to a round.
* `WT` is sufficient, not necessary: an ill-typed term can still be adequate.
* The target is `Prog`. The reading of the surface language as terms of this calculus is not
  formalised.
* Adequacy of linear state passing against a state-monad reading is a known result (linear
  types and monads; uniqueness typing), and `representation_independence` is the first-order,
  one-directional instance of representation independence for an abstract type. What is
  specific here: the handle is a model-checker state, the relation is a forward simulation on
  good outcomes, and the log is preserved.
-/

namespace Composed

namespace Source

open Prog

/-! ## Syntax and run-time values -/

/-- Variables. -/
abbrev Var := Nat

/-- A run-time value: a datum, or a handle, which is the handler's state. -/
inductive Val (D τ : Type) where
  | data (d : D) : Val D τ
  | hnd (t : τ) : Val D τ

/-- What a generic data primitive sees of a value: a datum, or a handle's representation
through `ob`. -/
def Val.obs {D τ : Type} (ob : τ → D) : Val D τ → D
  | .data d => d
  | .hnd t => ob t

/-- Rebind one variable. -/
def upd {α : Type} (f : Var → α) (x : Var) (v : α) : Var → α := fun y => if y = x then v else f y

theorem upd_same {α : Type} (f : Var → α) (x : Var) (v : α) : upd f x v x = v := by
  simp [upd]

theorem upd_other {α : Type} (f : Var → α) {x y : Var} (v : α) (h : y ≠ x) :
    upd f x v y = f y := by
  simp [upd, h]

theorem upd_upd {α : Type} (f : Var → α) (x : Var) (v v' : α) :
    upd (upd f x v) x v' = upd f x v' := by
  funext y
  simp only [upd]
  split <;> rfl

theorem upd_self {α : Type} (f : Var → α) (x : Var) : upd f x (f x) = f := by
  funext y
  simp only [upd]
  split
  · next h => rw [h]
  · rfl

/-- An environment: a run-time value for every variable. -/
abbrev Env (D τ : Type) := Var → Val D τ

/-- Terms. The syntax does not say which variables hold handles. -/
inductive Tm (E : Type → Type) (ρ ε D : Type) : Type 1 where
  /-- Return the datum `x` and the handle `h`. -/
  | ret (x h : Var) : Tm E ρ ε D
  /-- `let x = a(ys); k`: a step-layer program over the workload state. -/
  | act (x : Var) (a : List D → Act ρ ε D) (ys : List Var) (k : Tm E ρ ε D) : Tm E ρ ε D
  /-- `let (h', x) = h.c(ys); k`: an operation on the handle `h`; `enc` reads its result as a
  datum. -/
  | op {β : Type} (h' x : Var) (c : List D → E β) (enc : β → D) (h : Var) (ys : List Var)
      (k : Tm E ρ ε D) : Tm E ρ ε D
  /-- `let y = x; k`: alias a value. -/
  | cp (y x : Var) (k : Tm E ρ ε D) : Tm E ρ ε D
  /-- Branch on `x`. -/
  | ite (p : D → Bool) (x : Var) (e₁ e₂ : Tm E ρ ε D) : Tm E ρ ε D
  /-- `let (h', x) = { e₁ }; e₂`. -/
  | bnd (h' x : Var) (e₁ e₂ : Tm E ρ ε D) : Tm E ρ ε D
  /-- Run `body`, which returns `(d, handle)`; on `dec d = .inl a` rebind `h` and `x := a` and go
  round again, on `.inr b` return `b` and the handle. -/
  | iter (dec : D → D ⊕ D) (x h : Var) (body : Tm E ρ ε D) : Tm E ρ ε D
  /-- `let h = mk(ys); k`: construct a handle from data. `mk` builds a handler state of the
  representation `τ'`, so the term names a representation; it has a run only under a handler
  whose state type is `τ'`. No typing rule admits it. -/
  | forge (τ' : Type) (h : Var) (mk : List D → τ') (ys : List Var) (k : Tm E ρ ε D) : Tm E ρ ε D

variable {E : Type → Type} {ρ ε D τ : Type}

/-- A pure data primitive: `let x = f(ys); k`. Equality of two values is
`prim x (fun ds => if ds[0]! = ds[1]! then tt else ff) [y, z] k`. -/
def Tm.prim (x : Var) (f : List D → D) (ys : List Var) (k : Tm E ρ ε D) : Tm E ρ ε D :=
  .act x (fun ds => Act.pure (f ds)) ys k

/-- The arguments a data position reads: every value, observed. -/
def obsArgs (ob : τ → D) (env : Env D τ) (ys : List Var) : List D :=
  ys.map fun y => (env y).obs ob

/-! ## The source semantics -/

/-- `SEval hd ob e env s tr o`: from `env` and the workload state `s`, the term `e` performs the
operations `tr` under the handler `hd` and ends in `o`: `.ok (d, t') s'` returns the datum `d`
and a handle holding `t'`; `.err e s'` is a failure, of a workload step or of the handler. A
handle is the handler's state, held in `env`. An `op`, a `ret` or an `iter` on a variable that
holds no handle has no run. -/
inductive SEval (hd : Handler E τ ε) (ob : τ → D) :
    Tm E ρ ε D → Env D τ → ρ → List (Event E) → Out ρ ε (D × τ) → Prop where
  | ret {x h : Var} {env : Env D τ} {s : ρ} {t : τ} (hh : env h = .hnd t) :
      SEval hd ob (.ret x h) env s [] (.ok ((env x).obs ob, t) s)
  | actOk {x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ}
      {s s' : ρ} {d : D} {tr : List (Event E)} {o : Out ρ ε (D × τ)}
      (ha : (a (obsArgs ob env ys)).Run s (.ok d s'))
      (hk : SEval hd ob k (upd env x (.data d)) s' tr o) :
      SEval hd ob (.act x a ys k) env s tr o
  | actErr {x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ}
      {s s' : ρ} {e : ε} (ha : (a (obsArgs ob env ys)).Run s (.err e s')) :
      SEval hd ob (.act x a ys k) env s [] (.err e s')
  | opOk {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {r : β} {tr : List (Event E)}
      {o : Out ρ ε (D × τ)} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.ok r t'))
      (hk : SEval hd ob k (upd (upd env h' (.hnd t')) x (.data (enc r))) s tr o) :
      SEval hd ob (.op h' x c enc h ys k) env s (⟨c (obsArgs ob env ys), r⟩ :: tr) o
  | opErr {β : Type} {h' x : Var} {c : List D → E β} {enc : β → D} {h : Var} {ys : List Var}
      {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {t t' : τ} {e : ε} (hh : env h = .hnd t)
      (hc : (hd β (c (obsArgs ob env ys))).Run t (.err e t')) :
      SEval hd ob (.op h' x c enc h ys k) env s [] (.err e s)
  | cp {y x : Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ} {tr : List (Event E)}
      {o : Out ρ ε (D × τ)} (hk : SEval hd ob k (upd env y (env x)) s tr o) :
      SEval hd ob (.cp y x k) env s tr o
  | iteT {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {o : Out ρ ε (D × τ)} (hp : p ((env x).obs ob) = true)
      (he : SEval hd ob e₁ env s tr o) : SEval hd ob (.ite p x e₁ e₂) env s tr o
  | iteF {p : D → Bool} {x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {o : Out ρ ε (D × τ)} (hp : p ((env x).obs ob) = false)
      (he : SEval hd ob e₂ env s tr o) : SEval hd ob (.ite p x e₁ e₂) env s tr o
  | bndOk {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {d : D} {t' : τ}
      {tr₁ tr₂ : List (Event E)} {o : Out ρ ε (D × τ)}
      (h₁ : SEval hd ob e₁ env s tr₁ (.ok (d, t') s'))
      (h₂ : SEval hd ob e₂ (upd (upd env h' (.hnd t')) x (.data d)) s' tr₂ o) :
      SEval hd ob (.bnd h' x e₁ e₂) env s (tr₁ ++ tr₂) o
  | bndErr {h' x : Var} {e₁ e₂ : Tm E ρ ε D} {env : Env D τ} {s s' : ρ} {e : ε}
      {tr : List (Event E)} (h₁ : SEval hd ob e₁ env s tr (.err e s')) :
      SEval hd ob (.bnd h' x e₁ e₂) env s tr (.err e s')
  | iterAgain {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {d a : D} {t' : τ} {tr₁ tr₂ : List (Event E)} {o : Out ρ ε (D × τ)}
      (hb : SEval hd ob body env s tr₁ (.ok (d, t') s')) (hdec : dec d = .inl a)
      (hl : SEval hd ob (.iter dec x h body) (upd (upd env h (.hnd t')) x (.data a)) s' tr₂ o) :
      SEval hd ob (.iter dec x h body) env s (tr₁ ++ tr₂) o
  | iterDone {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {d b : D} {t' : τ} {tr : List (Event E)}
      (hb : SEval hd ob body env s tr (.ok (d, t') s')) (hdec : dec d = .inr b) :
      SEval hd ob (.iter dec x h body) env s tr (.ok (b, t') s')
  | iterErr {dec : D → D ⊕ D} {x h : Var} {body : Tm E ρ ε D} {env : Env D τ} {s s' : ρ}
      {e : ε} {tr : List (Event E)} (hb : SEval hd ob body env s tr (.err e s')) :
      SEval hd ob (.iter dec x h body) env s tr (.err e s')
  | forge {h : Var} {mk : List D → τ} {ys : List Var} {k : Tm E ρ ε D} {env : Env D τ} {s : ρ}
      {tr : List (Event E)} {o : Out ρ ε (D × τ)}
      (hk : SEval hd ob k (upd env h (.hnd (mk (obsArgs ob env ys)))) s tr o) :
      SEval hd ob (.forge τ h mk ys k) env s tr o

/-! ## The type system -/

/-- `WT Γ ℓ e`: with the data variables `Γ` and the one live handle `ℓ`, the term `e` uses
handles linearly and opaquely. Every data position reads a variable of `Γ`; `ℓ` is consumed by
an `op`, a move (`cpHnd`) or the final `ret`, and by nothing else. -/
inductive WT : List Var → Var → Tm E ρ ε D → Prop where
  | ret {Γ : List Var} {ℓ x : Var} (hx : x ∈ Γ) : WT Γ ℓ (.ret x ℓ)
  | act {Γ : List Var} {ℓ x : Var} {a : List D → Act ρ ε D} {ys : List Var} {k : Tm E ρ ε D}
      (hys : ∀ y ∈ ys, y ∈ Γ) (hx : x ≠ ℓ) (hk : WT (x :: Γ) ℓ k) : WT Γ ℓ (.act x a ys k)
  | op {Γ : List Var} {ℓ h' x : Var} {β : Type} {c : List D → E β} {enc : β → D}
      {ys : List Var} {k : Tm E ρ ε D} (hys : ∀ y ∈ ys, y ∈ Γ) (hh' : h' ∉ Γ) (hx : x ≠ h')
      (hk : WT (x :: Γ) h' k) : WT Γ ℓ (.op h' x c enc ℓ ys k)
  | cpData {Γ : List Var} {ℓ y x : Var} {k : Tm E ρ ε D} (hx : x ∈ Γ) (hy : y ≠ ℓ)
      (hk : WT (y :: Γ) ℓ k) : WT Γ ℓ (.cp y x k)
  | cpHnd {Γ : List Var} {ℓ y : Var} {k : Tm E ρ ε D} (hy : y ∉ Γ) (hk : WT Γ y k) :
      WT Γ ℓ (.cp y ℓ k)
  | ite {Γ : List Var} {ℓ x : Var} {p : D → Bool} {e₁ e₂ : Tm E ρ ε D} (hx : x ∈ Γ)
      (h₁ : WT Γ ℓ e₁) (h₂ : WT Γ ℓ e₂) : WT Γ ℓ (.ite p x e₁ e₂)
  | bnd {Γ : List Var} {ℓ h' x : Var} {e₁ e₂ : Tm E ρ ε D} (h₁ : WT Γ ℓ e₁) (hh' : h' ∉ Γ)
      (hx : x ≠ h') (h₂ : WT (x :: Γ) h' e₂) : WT Γ ℓ (.bnd h' x e₁ e₂)
  | iter {Γ : List Var} {ℓ x : Var} {dec : D → D ⊕ D} {body : Tm E ρ ε D} (hx : x ∈ Γ)
      (hxl : x ≠ ℓ) (hb : WT Γ ℓ body) : WT Γ ℓ (.iter dec x ℓ body)

/-! ## The translation -/

/-- One round of a translated loop. -/
def iterK (dec : D → D ⊕ D) (tb : D → Prog E ρ ε D) : D → Prog E ρ ε (D ⊕ D) :=
  fun a => .bind (tb a) fun d => .act (Act.pure (dec d))

/-- Erase the handles: the term as a workload over `ρ`, from the data environment `δ`. -/
def trans : Tm E ρ ε D → (Var → D) → Prog E ρ ε D
  | .ret x _, δ => .act (Act.pure (δ x))
  | .act x a ys k, δ => .bind (.act (a (ys.map δ))) fun d => trans k (upd δ x d)
  | .op _ x c enc _ ys k, δ => .bind (.op (c (ys.map δ))) fun r => trans k (upd δ x (enc r))
  | .cp y x k, δ => trans k (upd δ y (δ x))
  | .ite p x e₁ e₂, δ => if p (δ x) then trans e₁ δ else trans e₂ δ
  | .bnd _ x e₁ e₂, δ => .bind (trans e₁ δ) fun d => trans e₂ (upd δ x d)
  | .iter dec x _ body, δ => .loop (iterK dec fun a => trans body (upd δ x a)) (δ x)
  | .forge _ _ _ _ k, δ => trans k δ

/-- The handler in the world: it runs on the second component. -/
abbrev worldH (ρ : Type) (hd : Handler E τ ε) : Handler E (ρ × τ) ε :=
  Handler.at (Lens.snd ρ τ) hd

/-- A world outcome read as a source outcome: a good one returns the handler's component as the
handle; a failure keeps the workload state only. -/
def src : Out (ρ × τ) ε D → Out ρ ε (D × τ)
  | .ok d w => .ok (d, w.2) w.1
  | .err e w => .err e w.1

theorem src_ok {O : Out (ρ × τ) ε D} {d : D} {t' : τ} {s' : ρ} (h : src O = .ok (d, t') s') :
    O = .ok d (s', t') := by
  cases O with
  | ok d' w => cases w; cases h; rfl
  | err e w => cases h

theorem src_err {O : Out (ρ × τ) ε D} {e : ε} {s' : ρ} (h : src O = .err e s') :
    ∃ t', O = .err e (s', t') := by
  cases O with
  | ok d' w => cases h
  | err e' w => cases w; cases h; exact ⟨_, rfl⟩

/-- `Rel Γ ℓ env δ t`: the environment holds the handler state `t` at the live handle `ℓ`, and
the data of `δ` on `Γ`. -/
def Rel (Γ : List Var) (ℓ : Var) (env : Env D τ) (δ : Var → D) (t : τ) : Prop :=
  env ℓ = .hnd t ∧ ∀ x ∈ Γ, env x = .data (δ x)

theorem Rel.notin {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) : ℓ ∉ Γ := fun hm => by
  have := (h.2 ℓ hm).symm.trans h.1
  cases this

theorem Rel.obs {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) (ob : τ → D) {x : Var} (hx : x ∈ Γ) : (env x).obs ob = δ x := by
  rw [h.2 x hx]; rfl

theorem Rel.args {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) (ob : τ → D) {ys : List Var} (hys : ∀ y ∈ ys, y ∈ Γ) :
    obsArgs ob env ys = ys.map δ :=
  List.map_congr_left fun y hy => h.obs ob (hys y hy)

theorem Rel.live {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t t₀ : τ}
    (h : Rel Γ ℓ env δ t) (hh : env ℓ = .hnd t₀) : t₀ = t := by
  have := hh.symm.trans h.1
  cases this
  rfl

/-- Bind a datum. -/
theorem Rel.data {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) {x : Var} (hx : x ≠ ℓ) (d : D) :
    Rel (x :: Γ) ℓ (upd env x (.data d)) (upd δ x d) t := by
  refine ⟨by rw [upd_other _ _ (Ne.symm hx)]; exact h.1, fun y hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx; rw [upd_same, upd_same]
  · rw [upd_other _ _ hyx, upd_other _ _ hyx]
    rcases List.mem_cons.1 hy with hy | hy
    · exact absurd hy hyx
    · exact h.2 y hy

/-- Bind the next live handle. -/
theorem Rel.hnd {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) {h' : Var} (hh' : h' ∉ Γ) (t' : τ) :
    Rel Γ h' (upd env h' (.hnd t')) δ t' := by
  refine ⟨upd_same _ _ _, fun y hy => ?_⟩
  have : y ≠ h' := fun he => hh' (he ▸ hy)
  rw [upd_other _ _ this]
  exact h.2 y hy

theorem Rel.mono {Γ Γ' : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) (hs : ∀ y ∈ Γ', y ∈ Γ) : Rel Γ' ℓ env δ t :=
  ⟨h.1, fun y hy => h.2 y (hs y hy)⟩

theorem Rel.dcongr {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ δ' : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) (hd : ∀ y ∈ Γ, δ' y = δ y) : Rel Γ ℓ env δ' t :=
  ⟨h.1, fun y hy => by rw [hd y hy]; exact h.2 y hy⟩

/-- The next round of a loop. -/
theorem Rel.round {Γ : List Var} {ℓ : Var} {env : Env D τ} {δ : Var → D} {t : τ}
    (h : Rel Γ ℓ env δ t) {x : Var} (hx : x ≠ ℓ) (a : D) (t' : τ) :
    Rel Γ ℓ (upd (upd env ℓ (.hnd t')) x (.data a)) (upd δ x a) t' :=
  ((h.hnd h.notin t').data hx a).mono fun _ hy => List.mem_cons_of_mem _ hy

/-- The environment of a closed run: the data of `δ`, and `t` at `ℓ`. -/
def initEnv (δ : Var → D) (ℓ : Var) (t : τ) : Env D τ := upd (fun x => .data (δ x)) ℓ (.hnd t)

theorem rel_initEnv {Γ : List Var} {ℓ : Var} (δ : Var → D) (t : τ) (hl : ℓ ∉ Γ) :
    Rel Γ ℓ (initEnv δ ℓ t) δ t :=
  ⟨upd_same _ _ _, fun _ hy => upd_other _ _ fun he => hl (he ▸ hy)⟩

/-! ## Runs in the world -/

theorem runL_wact {hd : Handler E τ ε} {α : Type} {y : Act ρ ε α} {s : ρ} {t : τ}
    {o : Out ρ ε α} (hy : y.Run s o) :
    RunL (worldH ρ hd) (.act (Act.zoom (Lens.fst ρ τ) y)) (s, t) []
      (o.mapState fun s' => (s', t)) :=
  .act ((Act.run_zoom (Lens.fst ρ τ) y (s, t) _).2 ⟨o, hy, rfl⟩)

theorem runL_wact_inv {hd : Handler E τ ε} {α : Type} {y : Act ρ ε α} {s : ρ} {t : τ}
    {tr : List (Event E)} {O : Out (ρ × τ) ε α}
    (hr : RunL (worldH ρ hd) (.act (Act.zoom (Lens.fst ρ τ) y)) (s, t) tr O) :
    tr = [] ∧ ∃ o, y.Run s o ∧ O = o.mapState fun s' => (s', t) := by
  obtain ⟨rfl, hx⟩ := runL_act_iff.1 hr
  obtain ⟨o, ho, rfl⟩ := (Act.run_zoom (Lens.fst ρ τ) y (s, t) O).1 hx
  exact ⟨rfl, o, ho, rfl⟩

theorem runL_wop {hd : Handler E τ ε} {β : Type} {c : E β} {s : ρ} {t : τ} {o : Out τ ε β}
    (hc : (hd β c).Run t o) :
    RunL (worldH ρ hd) (.op c) (s, t) (o.log c) (o.mapState fun t' => (s, t')) := by
  have h := RunL.op (h := worldH ρ hd)
    ((Act.run_zoom (Lens.snd ρ τ) (hd β c) (s, t) _).2 ⟨o, hc, rfl⟩)
  rw [log_mapState] at h
  exact h

theorem runL_wop_inv {hd : Handler E τ ε} {β : Type} {c : E β} {s : ρ} {t : τ}
    {tr : List (Event E)} {O : Out (ρ × τ) ε β} (hr : RunL (worldH ρ hd) (.op c) (s, t) tr O) :
    ∃ o, (hd β c).Run t o ∧ tr = o.log c ∧ O = o.mapState fun t' => (s, t') := by
  obtain ⟨rfl, hx⟩ := runL_op_iff.1 hr
  obtain ⟨o, ho, rfl⟩ := (Act.run_zoom (Lens.snd ρ τ) (hd β c) (s, t) O).1 hx
  exact ⟨o, ho, log_mapState _ _ _, rfl⟩

/-- One round of a translated loop, in the world. -/
theorem runL_round {hd : Handler E τ ε} {dec : D → D ⊕ D} {tb : D → Prog E ρ ε D} {a d : D}
    {w w' : ρ × τ} {tr : List (Event E)}
    (hr : RunL (worldH ρ hd) (inWorld τ (tb a)) w tr (.ok d w')) :
    RunL (worldH ρ hd) (inWorld τ (iterK dec tb a)) w tr (.ok (dec d) w') := by
  obtain ⟨s', t'⟩ := w'
  have h := RunL.bindOk (f := fun d => .act (Act.zoom (Lens.fst ρ τ) (Act.pure (dec d)))) hr
    (runL_wact (hd := hd) (t := t') (Act.run_pure.2 rfl : (Act.pure (dec d) : Act ρ ε _).Run s' _))
  rw [List.append_nil] at h
  exact h

theorem runL_round_inv {hd : Handler E τ ε} {dec : D → D ⊕ D} {tb : D → Prog E ρ ε D} {a : D}
    {w : ρ × τ} {tr : List (Event E)} {O : Out (ρ × τ) ε (D ⊕ D)}
    (hr : RunL (worldH ρ hd) (inWorld τ (iterK dec tb a)) w tr O) :
    (∃ d w', RunL (worldH ρ hd) (inWorld τ (tb a)) w tr (.ok d w') ∧ O = .ok (dec d) w') ∨
    (∃ e w', RunL (worldH ρ hd) (inWorld τ (tb a)) w tr (.err e w') ∧ O = .err e w') := by
  have hr' : RunL (worldH ρ hd) (.bind (inWorld τ (tb a)) fun d =>
      .act (Act.zoom (Lens.fst ρ τ) (Act.pure (dec d)))) w tr O := hr
  rcases runL_bind_iff.1 hr' with ⟨d, ⟨s', t'⟩, tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w', h₁, rfl⟩
  · obtain ⟨rfl, o, ho, rfl⟩ := runL_wact_inv h₂
    rw [Act.run_pure] at ho
    subst ho
    rw [List.append_nil]
    exact Or.inl ⟨d, _, h₁, rfl⟩
  · exact Or.inr ⟨e, w', h₁, rfl⟩

/-! ## Adequacy -/

/-- Source runs are world runs of the translation. -/
theorem world_of_seval {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {env : Env D τ}
    {s : ρ} {tr : List (Event E)} {o : Out ρ ε (D × τ)} (hs : SEval hd ob e env s tr o) :
    ∀ {Γ : List Var} {ℓ : Var} {δ : Var → D} {t : τ}, WT Γ ℓ e → Rel Γ ℓ env δ t →
      ∃ O, RunL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr O ∧ src O = o := by
  induction hs with
  | @ret x h env s t₀ hh =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ret hx =>
      obtain rfl := hrel.live hh
      refine ⟨.ok (δ x) (s, t₀), runL_wact (Act.run_pure.2 rfl), ?_⟩
      simp only [src, hrel.obs ob hx]
  | @actOk x a ys k env s s' d tr o ha _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | act hys hx hk =>
      obtain ⟨O, hO, rfl⟩ := ih hk (hrel.data hx d)
      rw [hrel.args ob hys] at ha
      exact ⟨O, RunL.bindOk (runL_wact ha) hO, rfl⟩
  | @actErr x a ys k env s s' e ha =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | act hys hx hk =>
      rw [hrel.args ob hys] at ha
      exact ⟨.err e (s', t), RunL.bindErr (runL_wact ha), rfl⟩
  | @opOk β h' x c enc h ys k env s t₀ t' r tr o hh hc _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      obtain ⟨O, hO, rfl⟩ := ih hk ((hrel.hnd hh' t').data hx (enc r))
      rw [hrel.args ob hys] at hc ⊢
      exact ⟨O, RunL.bindOk (runL_wop hc) hO, rfl⟩
  | @opErr β h' x c enc h ys k env s t₀ t' e hh hc =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | op hys hh' hx hk =>
      obtain rfl := hrel.live hh
      rw [hrel.args ob hys] at hc
      exact ⟨.err e (s, t'), RunL.bindErr (runL_wop hc), rfl⟩
  | @cp y x k env s tr o _ ih =>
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
  | @iteT p x e₁ e₂ env s tr o hp _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      rw [hrel.obs ob hx] at hp
      obtain ⟨O, hO, rfl⟩ := ih h₁ hrel
      refine ⟨O, ?_, rfl⟩
      simp only [trans, hp, ite_true]
      exact hO
  | @iteF p x e₁ e₂ env s tr o hp _ ih =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | ite hx h₁ h₂ =>
      rw [hrel.obs ob hx] at hp
      obtain ⟨O, hO, rfl⟩ := ih h₂ hrel
      refine ⟨O, ?_, rfl⟩
      simp only [trans, hp]
      exact hO
  | @bndOk h' x e₁ e₂ env s s' d t' tr₁ tr₂ o _ _ ih₁ ih₂ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | bnd h₁ hh' hx h₂ =>
      obtain ⟨O₁, hO₁, he₁⟩ := ih₁ h₁ hrel
      obtain rfl := src_ok he₁
      obtain ⟨O, hO, rfl⟩ := ih₂ h₂ ((hrel.hnd hh' t').data hx d)
      exact ⟨O, RunL.bindOk hO₁ hO, rfl⟩
  | @bndErr h' x e₁ e₂ env s s' e tr _ ih₁ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | bnd h₁ hh' hx h₂ =>
      obtain ⟨O₁, hO₁, he₁⟩ := ih₁ h₁ hrel
      obtain ⟨t', rfl⟩ := src_err he₁
      exact ⟨_, RunL.bindErr hO₁, rfl⟩
  | @iterAgain dec x h body env s s' d a t' tr₁ tr₂ o _ hdec _ ih₁ ih₂ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      obtain ⟨O₁, hO₁, he₁⟩ := ih₁ hb hrel
      obtain rfl := src_ok he₁
      obtain ⟨O, hO, rfl⟩ := ih₂ (WT.iter hx hxl hb) (hrel.round hxl a t')
      refine ⟨O, ?_, rfl⟩
      simp only [trans, upd_upd, upd_same] at hO
      rw [← upd_self δ x] at hO₁
      have h₁ := runL_round (dec := dec) (tb := fun a => trans body (upd δ x a)) hO₁
      rw [hdec] at h₁
      exact RunL.loop (RunL.bindOk h₁ hO)
  | @iterDone dec x h body env s s' d b t' tr _ hdec ih₁ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      obtain ⟨O₁, hO₁, he₁⟩ := ih₁ hb hrel
      obtain rfl := src_ok he₁
      rw [← upd_self δ x] at hO₁
      have h₁ := runL_round (dec := dec) (tb := fun a => trans body (upd δ x a)) hO₁
      rw [hdec] at h₁
      have h₂ : RunL (worldH ρ hd)
          (again (fun a => inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) (.inr b))
          (s', t') [] (.ok b (s', t')) := RunL.act (Act.run_pure.2 rfl)
      have h₃ := RunL.bindOk h₁ h₂
      rw [List.append_nil] at h₃
      exact ⟨.ok b (s', t'), RunL.loop h₃, rfl⟩
  | @iterErr dec x h body env s s' e tr _ ih₁ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt with
    | iter hx hxl hb =>
      obtain ⟨O₁, hO₁, he₁⟩ := ih₁ hb hrel
      obtain ⟨t', rfl⟩ := src_err he₁
      rw [← upd_self δ x] at hO₁
      exact ⟨_, RunL.loop (RunL.bindErr (RunL.bindErr hO₁)), rfl⟩
  | forge _ _ =>
    intro Γ ℓ δ t hwt hrel
    cases hwt

/-- The rounds of a translated loop are the rounds of the source loop. -/
theorem seval_of_loopRun {hd : Handler E τ ε} (ob : τ → D) {Γ : List Var} {ℓ x : Var}
    {dec : D → D ⊕ D} {body : Tm E ρ ε D} {δ : Var → D} (hxl : x ≠ ℓ)
    (ihb : ∀ {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} {tr : List (Event E)}
      {O : Out (ρ × τ) ε D}, Rel Γ ℓ env δ t →
      RunL (worldH ρ hd) (inWorld τ (trans body δ)) (s, t) tr O →
      SEval hd ob body env s tr (src O))
    {a : D} {w : ρ × τ} {tr : List (Event E)} {O : Out (ρ × τ) ε D}
    (hl : LoopRun (worldH ρ hd)
      (fun a => inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) a w tr O) :
    ∀ {env : Env D τ}, Rel Γ ℓ env (upd δ x a) w.2 →
      SEval hd ob (.iter dec x ℓ body) env w.1 tr (src O) := by
  induction hl with
  | @again a a' w w' tr₁ tr₂ O hk _ ih =>
    intro env hrel
    rcases runL_round_inv hk with ⟨d, w'', h₁, he⟩ | ⟨e, w'', _, he⟩
    · simp only [Out.ok.injEq] at he
      obtain ⟨hdec, rfl⟩ := he
      have hrel' := hrel.round hxl a' w'.2
      rw [upd_upd] at hrel'
      exact .iterAgain (ihb hrel h₁) hdec.symm (ih hrel')
    · cases he
  | @done a b w w' tr hk =>
    intro env hrel
    rcases runL_round_inv hk with ⟨d, w'', h₁, he⟩ | ⟨e, w'', _, he⟩
    · simp only [Out.ok.injEq] at he
      obtain ⟨hdec, rfl⟩ := he
      exact .iterDone (ihb hrel h₁) hdec.symm
    · cases he
  | @err a e w w' tr hk =>
    intro env hrel
    rcases runL_round_inv hk with ⟨d, w'', _, he⟩ | ⟨e', w'', h₁, he⟩
    · cases he
    · cases he
      exact .iterErr (ihb hrel h₁)

/-- World runs of the translation are source runs. -/
theorem seval_of_world {hd : Handler E τ ε} (ob : τ → D) : ∀ (e : Tm E ρ ε D) {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} {s : ρ} {tr : List (Event E)}
    {O : Out (ρ × τ) ε D}, WT Γ ℓ e → Rel Γ ℓ env δ t →
    RunL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr O → SEval hd ob e env s tr (src O) := by
  intro e
  induction e with
  | ret x h =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt with
    | ret hx =>
      obtain ⟨rfl, o, ho, rfl⟩ := runL_wact_inv hr
      rw [Act.run_pure] at ho
      subst ho
      have := SEval.ret (hd := hd) (ob := ob) (x := x) (s := s) hrel.1
      rw [hrel.obs ob hx] at this
      exact this
  | act x a ys k ih =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt with
    | act hys hx hk =>
      rcases runL_bind_iff.1 hr with ⟨d, w', tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w', h₁, rfl⟩
      · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv h₁
        cases o with
        | err _ _ => cases he
        | ok d' s' =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .actOk ho (ih hk (hrel.data hx d) h₂)
      · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv h₁
        cases o with
        | ok _ _ => cases he
        | err e' s' =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .actErr ho
  | op h' x c enc h ys k ih =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt with
    | op hys hh' hx hk =>
      rcases runL_bind_iff.1 hr with ⟨r, w', tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨e, w', h₁, rfl⟩
      · obtain ⟨o, ho, rfl, he⟩ := runL_wop_inv h₁
        cases o with
        | err _ _ => cases he
        | ok r' t' =>
          cases he
          rw [← hrel.args ob hys] at ho ⊢
          exact .opOk hrel.1 ho (ih hk ((hrel.hnd hh' t').data hx (enc r)) h₂)
      · obtain ⟨o, ho, rfl, he⟩ := runL_wop_inv h₁
        cases o with
        | ok _ _ => cases he
        | err e' t' =>
          cases he
          rw [← hrel.args ob hys] at ho
          exact .opErr hrel.1 ho
  | cp y x k ih =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt with
    | cpData hx hy hk =>
      refine .cp (ih hk ?_ hr)
      rw [hrel.2 x hx]
      exact hrel.data hy _
    | cpHnd hy hk =>
      refine .cp (ih hk ?_ hr)
      rw [hrel.1]
      exact (hrel.hnd hy t).dcongr fun z hz => upd_other _ _ fun he => hy (he ▸ hz)
  | ite p x e₁ e₂ ih₁ ih₂ =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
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
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt with
    | bnd h₁ hh' hx h₂ =>
      rcases runL_bind_iff.1 hr with ⟨d, ⟨s', t'⟩, tr₁, tr₂, hr₁, hr₂, rfl⟩ | ⟨e, w', hr₁, rfl⟩
      · exact .bndOk (ih₁ h₁ hrel hr₁) (ih₂ h₂ ((hrel.hnd hh' t').data hx d) hr₂)
      · exact .bndErr (ih₁ h₁ hrel hr₁)
  | iter dec x h body ih =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt with
    | iter hx hxl hb =>
      have hl := loopRun_of_runL (k := fun a =>
        inWorld τ (iterK dec (fun a => trans body (upd δ x a)) a)) hr
      refine seval_of_loopRun ob hxl (fun hrel' hr' => ih hb hrel' hr') hl (w := (s, t)) ?_
      rw [upd_self]
      exact hrel
  | forge τ' h mk ys k _ =>
    intro Γ ℓ δ env t s tr O hwt hrel hr
    cases hwt

/-- **Adequacy.** For a well-typed term whose live handle holds `t`, the source runs are exactly
the logged runs of its translation in the world, from `(s, t)`, with the same log. -/
theorem adequacy {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s : ρ)
    (tr : List (Event E)) (o : Out ρ ε (D × τ)) :
    SEval hd ob e env s tr o ↔
      ∃ O, RunL (worldH ρ hd) (inWorld τ (trans e δ)) (s, t) tr O ∧ src O = o :=
  ⟨fun hs => world_of_seval hs hwt hrel,
   fun ⟨_, hr, he⟩ => he ▸ seval_of_world ob e hwt hrel hr⟩

/-- Adequacy for good runs: the returned handle is the handler's component of the world. -/
theorem adequacy_ok {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s s' : ρ)
    (tr : List (Event E)) (d : D) (t' : τ) :
    SEval hd ob e env s tr (.ok (d, t') s') ↔
      RunL (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ)) (s, t) tr (.ok d (s', t')) := by
  rw [adequacy ob hwt hrel]
  constructor
  · rintro ⟨O, hr, he⟩
    exact src_ok he ▸ hr
  · intro hr
    exact ⟨_, hr, rfl⟩

/-- Adequacy for failures: a source failure carries no handle, and the world's failure ends in
some handler state. -/
theorem adequacy_err {hd : Handler E τ ε} (ob : τ → D) {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (s s' : ρ)
    (tr : List (Event E)) (err : ε) :
    SEval hd ob e env s tr (.err err s') ↔
      ∃ t', RunL (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ)) (s, t) tr
        (.err err (s', t')) := by
  rw [adequacy ob hwt hrel]
  constructor
  · rintro ⟨O, hr, he⟩
    obtain ⟨t', rfl⟩ := src_err he
    exact ⟨t', hr⟩
  · rintro ⟨t', hr⟩
    exact ⟨_, hr, rfl⟩

/-! ## The frame -/

/-- **The frame, in source terms.** The handle a good run of a well-typed term returns is the
initial one after the logged operations, in order: workload steps, aliasing and blocks do not
change it, and no operation is undone or performed off the log. -/
theorem frame {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t t' : τ} {s s' : ρ} {tr : List (Event E)} {d : D}
    (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) (hs : SEval hd ob e env s tr (.ok (d, t') s')) :
    Replay hd tr t t' :=
  frame_runL ((adequacy_ok ob hwt hrel s s' tr d t').1 hs) (framed_inWorld _) trivial

/-- A good run that performs no operation returns the handle it was given. -/
theorem frame_nil {hd : Handler E τ ε} {ob : τ → D} {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var}
    {δ : Var → D} {env : Env D τ} {t t' : τ} {s s' : ρ} {d : D} (hwt : WT Γ ℓ e)
    (hrel : Rel Γ ℓ env δ t) (hs : SEval hd ob e env s [] (.ok (d, t') s')) : t' = t :=
  (frame hwt hrel hs).nil_eq

/-! ## Opacity -/

/-- **Opacity is representation independence.** If `h₁` simulates `h₂` through `R`, every good
run of a well-typed term under `h₁`, from a handle `R`-related to `t₂`, is matched under `h₂`:
the same log, the same datum, the same workload state, `R`-related returned handles. The two
handlers have their own state types and their own observation functions; the environments agree
on the data of `Γ` only. -/
theorem representation_independence {τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) (ob₁ : τ₁ → D) (ob₂ : τ₂ → D) {e : Tm E ρ ε D}
    {Γ : List Var} {ℓ : Var} {δ : Var → D} {env₁ : Env D τ₁} {env₂ : Env D τ₂} {t₁ t₁' : τ₁}
    {t₂ : τ₂} {s s' : ρ} {tr : List (Event E)} {d : D} (hwt : WT Γ ℓ e)
    (hrel₁ : Rel Γ ℓ env₁ δ t₁) (hrel₂ : Rel Γ ℓ env₂ δ t₂) (hR : R t₁ t₂)
    (hs : SEval h₁ ob₁ e env₁ s tr (.ok (d, t₁') s')) :
    ∃ t₂', SEval h₂ ob₂ e env₂ s tr (.ok (d, t₂') s') ∧ R t₁' t₂' := by
  have hr := (adequacy_ok ob₁ hwt hrel₁ s s' tr d t₁').1 hs
  obtain ⟨o₂, ho₂, he, hw⟩ := runL_sim (hsim_world (ρ := ρ) hh) hr trivial
    (inWorld τ₂ (trans e δ)) (s, t₂) (psim_world R _) ⟨rfl, hR⟩
  cases o₂ with
  | err _ _ => cases he
  | ok d₂ w₂ =>
    obtain ⟨s₂, t₂'⟩ := w₂
    cases he
    obtain ⟨hs', hR'⟩ := hw
    cases hs'
    exact ⟨t₂', (adequacy_ok ob₂ hwt hrel₂ s s' tr d t₂').2 ho₂, hR'⟩

/-- A well-typed term cannot see how a handle is represented: its runs are the same under any
two observation functions. -/
theorem obs_irrelevant {hd : Handler E τ ε} (ob₁ ob₂ : τ → D) {e : Tm E ρ ε D} {Γ : List Var}
    {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ} (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t)
    (s : ρ) (tr : List (Event E)) (o : Out ρ ε (D × τ)) :
    SEval hd ob₁ e env s tr o ↔ SEval hd ob₂ e env s tr o := by
  rw [adequacy ob₁ hwt hrel, adequacy ob₂ hwt hrel]

/-! ## Soundness -/

/-- A postcondition over worlds, read on a source outcome. A failure carries no handle, so its
postcondition holds in the workload state and some handler state. -/
def SPost (Q : D → ρ × τ → Prop) (Er : ε → ρ × τ → Prop) : Out ρ ε (D × τ) → Prop
  | .ok (d, t') s' => Q d (s', t')
  | .err e s' => ∃ t', Er e (s', t')

/-- **Soundness transfers to the source.** A precondition of the translation, proved against a
specification of the operations, holds of every source run under every handler that refines the
specification. -/
theorem source_sound {hd : Handler E τ ε} {sp : OpSpec E τ ε} (href : Refines hd sp) (ob : τ → D)
    {e : Tm E ρ ε D} {Γ : List Var} {ℓ : Var} {δ : Var → D} {env : Env D τ} {t : τ}
    (hwt : WT Γ ℓ e) (hrel : Rel Γ ℓ env δ t) {Q : D → ρ × τ → Prop} {Er : ε → ρ × τ → Prop}
    {s : ρ} (hw : Prog.wlp (OpSpec.at (Lens.snd ρ τ) sp) (inWorld τ (trans e δ)) Q Er (s, t))
    {tr : List (Event E)} {o : Out ρ ε (D × τ)} (hs : SEval hd ob e env s tr o) :
    SPost Q Er o := by
  obtain ⟨O, hr, rfl⟩ := (adequacy ob hwt hrel s tr o).1 hs
  have hp := soundness (Handler.refines_at (Lens.snd ρ τ) href) _ Q Er (s, t) hw O
    (run_of_runL hr)
  cases O with
  | ok d w => exact hp
  | err e w => exact ⟨w.2, hp⟩

end Source

end Composed
