import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.EffectsTokenRing
import Pipeline.Surface.GenG.RingMutants
import Pipeline.Surface.GenG.RingStrict

/-!
# Compiled verdicts about models with effects (M11)

`spock/examples/effects/token_ring.spock` through the typed translator's effect form (`trFx`): the ring's actions keep their
operations on the interface `Net`, and each model's handler (`Bag`, `Fifo`, `Lossy`) is the
model's `ops`. Each theorem runs the translator, the link's syntactic check (`FxModel.wfB`), the
search of the handler-substituted model, its check and the commit check in one closed term
that `native_decide` evaluates. Axioms: Lean's three and that theorem's `native_decide` axiom.

`ElabSafeFx.transfers` and `ElabRefinesFx.transfers` (Surface/Verify) then give each verdict
for every handler that conforms to the model's.

`tokenRingLive_transfers_fair` and `tokenRingLive_arrives_transfers` are the liveness part
(F0019 S4c, `Pipeline/FxLive.lean`): for every conforming handler and every behaviour that
serves `deliver`; `tokenRingLive_needs_served` is the behaviour that does not.

The negatives are `ci/effects`: handlers that break the ring (`ring_mutants.spock`) and a
workload that guards on an operation's result (`ring_strict.spock`).
-/

namespace Pipeline.Proofs.ElabFx

open Pipeline.Surface


/-- The token ring over an unordered network: 6 states of the substituted model. -/
theorem tokenRingBag : ElabSafeFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "bag" :=
  elabSafeFxK (fuel := 100) (by native_decide)

/-- Over a FIFO network. -/
theorem tokenRingFifo : ElabSafeFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "fifo" :=
  elabSafeFxK (fuel := 100) (by native_decide)

/-- Over the `lossy` network. Its lost send returns the network unchanged and `pass` then keeps
the token, so a loss is a self-loop: the substituted model has `bag`'s 6 states and the same
state-changing steps (`Proofs.Nonvacuity.Lossy.lossy_eq_bag`). No reachable behaviour loses a
token, and this verdict says nothing `tokenRingBag` does not. -/
theorem tokenRingLossy : ElabSafeFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "lossy" :=
  elabSafeFxK (fuel := 100) (by native_decide)

/-- `live`: the lossy ring with its deliveries weakly fair refines `ring_spec::main`, liveness
included, as a statement about the substituted model; and it is safe. -/
theorem tokenRingLive : ElabRefinesFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0 :=
  elabRefinesFxK (fuel := 100) (by native_decide)

theorem tokenRingLiveSafe : ElabSafeFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" :=
  elabSafeFxK (fuel := 100) (by native_decide)

/-- **The link on `bag`**: under every handler that conforms to `Bag`, over any state type,
`at_most_one` holds at every state of every behaviour of the ring. -/
theorem tokenRingBag_transfers :
    ∃ r, (Tr.Frontend.ofJson GenG.effectsTokenRing).fxMeaning "bag" = .ok r ∧ Safe r.model.subst ∧
      ∀ (τ : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ),
        r.model.Conforms R hd t₀ → ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ),
          r.model.Behavior hd t₀ b → ∀ k, ∀ φ ∈ r.model.invs,
            TypedTLA.evalM r.model.cfg .empty (Model.env (b k).1) φ = .ok (.bool true) :=
  tokenRingBag.transfers

/-- The statement is about something: the workload's two invariants (its data fields' type
invariant and `at_most_one`), the handler's type invariant, and the three operations. -/
example : checkElabFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "bag" (fun F => F.invs.length == 2 && F.hinvs.length == 1
    && F.ops.map (·.1) == ["Net.new", "Net.send", "Net.recv"]) = true := by native_decide

/-! ## Negatives -/

/-- The fixture's own `bag` is the corpus one. -/
theorem mutantsBag : ElabSafeFx (Tr.Frontend.ofJson GenG.ringMutants) "bag" :=
  elabSafeFxK (fuel := 100) (by native_decide)

/-- **A mutant handler breaks the invariant**: over `Dup`, whose `recv` hands the token over
and keeps it, the substituted model is not safe (a replayed trace to two holders). -/
theorem dupUnsafe : OfElabFx (Tr.Frontend.ofJson GenG.ringMutants) "dup" (fun F => ¬ Safe F.subst) :=
  checkElabFx_sound (check := fun F => refuteB F.subst 100) (fun _ => refuteB_sound)
    (by native_decide)

theorem dupNotFxSafe : OfElabFx (Tr.Frontend.ofJson GenG.ringMutants) "dup" (¬ FxSafe ·) :=
  dupUnsafe.imp fun _ h => ⟨h.1, fun hs => h.2 hs.safe⟩

/-- The effect forms of two models a front end gives, with a property of the pair. -/
def bothFx (fe : Frontend) (m₁ m₂ : String) (check : FxModel → FxModel → Bool) : Bool :=
  match fe.fxMeaning m₁, fe.fxMeaning m₂ with
  | .ok F, .ok G => check F.model G.model
  | _, _ => false

/-- **The link read backwards**: `Dup` conforms to `Bag` under no relation. `bag` is safe, so
every conforming handler keeps `at_most_one`; the ring over `Dup` reaches two holders. -/
theorem dupNotConforming :
    ∃ F G, (Tr.Frontend.ofJson GenG.ringMutants).fxMeaning "bag" = .ok F ∧
      (Tr.Frontend.ofJson GenG.ringMutants).fxMeaning "dup" = .ok G ∧
      ∀ R : TypedTLA.Val → TypedTLA.Val → Prop,
        ¬ F.model.Conforms R (hdOf F.model.cfg G.model.ops) pre := by
  have h : bothFx (Tr.Frontend.ofJson GenG.ringMutants) "bag" "dup"
      (fun F G => verifyFxK F 100 && notConformsB F G.ops 100) = true := by native_decide
  unfold bothFx at h
  split at h
  · next F G hF hG =>
    simp only [Bool.and_eq_true] at h
    exact ⟨F, G, hF, hG, notConformsB_sound (verifyFxK_sound h.1) h.2⟩
  · cases h

/-- **A mutant handler breaks the refinement's step**: over `Dup` the refinement is not
verified. A rejection, not a refutation: the pipeline has no refuter for refinements. -/
example : checkElabRefineFx (Tr.Frontend.ofJson GenG.ringMutants) "dup_refines" 0
    (verifyFxRefineK · · · 100) = false := by native_decide

/-- **A mutant handler breaks the refinement's liveness only**: `Sink` says Delivered and
drops the token. The model is safe, the commit rule holds, and every step is a step of the
abstract ring (the refinement against the spec without its fairness is verified); with the
spec's `weakly_fair(arrive)` it is not. -/
example : checkElabRefineFx (Tr.Frontend.ofJson GenG.ringMutants) "sink" 0
    (fun F A f => verifyFxK F 100 && verifyFxRefineK F { A with fairness := [] } f 100 &&
      !verifyFxRefineK F A f 100) = true := by native_decide

/-- The strict workload over `Bag`, which never answers Lost: safe, and the commit rule
holds. -/
theorem strictBag : ElabSafeFx (Tr.Frontend.ofJson GenG.ringStrict) "strict_bag" :=
  elabSafeFxK (fuel := 100) (by native_decide)

/-- **The commit rule refuted**: over `Lossy`, a lost send has changed the network and the
guard on its result then refuses the step. The substituted model is safe as a transition
system (the stranded run is no step of it), and it is not committed, so it is not `FxSafe`.
spock refuses this file on its syntax; here the rule is decided per reachable state. -/
theorem strictLossyStrands :
    OfElabFx (Tr.Frontend.ofJson GenG.ringStrict) "strict_lossy" (fun F => Safe F.subst ∧ ¬ F.Committed) :=
  checkElabFx_sound (check := fun F => verifyK F.subst 100 && strandedB F 100)
    (fun _ h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨verifyK_sound h.1, strandedB_sound h.2⟩)
    (by native_decide)

example : checkElabFx (Tr.Frontend.ofJson GenG.ringStrict) "strict_lossy" (verifyFxK · 100) = false := by
  native_decide

/-! ## Liveness across handlers (F0019 S4c) -/

/-- `live` refines `ring_spec::main`, and the link's fairness hypotheses hold: `deliver`
passes the syntactic check and is a sub-action of `next` at the 6 reachable states. -/
theorem tokenRingLiveFair : ElabRefinesFxFair (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0 :=
  elabRefinesFxFairK (fuel := 100) (by native_decide)

/-- **The ring's liveness over every served handler.** Under every handler that conforms to
`Lossy`, over any state type, every behaviour of the ring that serves `deliver` (if `Lossy`
could deliver from a related state from some point on, a delivery the view sees follows)
maps, up to stuttering, onto a fair behaviour of the abstract ring: the token keeps
arriving. -/
theorem tokenRingLive_transfers_fair :
    ∃ r, (Tr.Frontend.ofJson GenG.effectsTokenRing).fxRefined "live" 0 = .ok r ∧
      ∀ (τ V : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ)
        (v : TypedTLA.Val × τ → V), r.model.Conforms R hd t₀ → FxModel.Sees R v →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), r.model.Behavior hd t₀ b →
          r.model.Served R hd v b →
          ∃ (α : TypedTLA.Behavior TypedTLA.Val) (g : Nat → Nat), r.spec.FairBehavior α ∧
            TypedTLA.StutterMap g ∧ ∀ n,
              TypedTLA.evalM r.model.cfg .empty (Model.env (b (g n)).1) r.map = .ok (α n) :=
  tokenRingLiveFair.transfers_fair

/-- **The negative: the lossy ring that never delivers.** `Lossy` conforms to itself, and
under it the ring has a behaviour (a token sent, then nothing: every later send is lost and
no delivery happens) that does not serve `deliver` and maps onto no fair behaviour of the
abstract ring. So `Served` cannot be dropped from `tokenRingLive_transfers_fair`. -/
theorem tokenRingLive_needs_served :
    OfElabRefineFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" 0 fun F A f =>
      F.Conforms Eq (hdOf F.cfg F.ops) pre ∧ ∃ b, F.Behavior (hdOf F.cfg F.ops) pre b ∧
        ¬ F.Served Eq (hdOf F.cfg F.ops) id b ∧
        ¬ ∃ (α : TypedTLA.Behavior TypedTLA.Val) (g : Nat → Nat), A.FairBehavior α ∧
          TypedTLA.StutterMap g ∧
          ∀ n, TypedTLA.evalM F.cfg .empty (Model.env (b (g n)).1) f = .ok (α n) :=
  checkElabRefineFx_sound (check := fun F A f => starvesB F A f 100)
    (fun _ _ _ => starvesB_sound) (by native_decide)

/-- The effect form with one temporal property of the workload's state, built from the
model's invariant `at_most_one` (`holders() <= 1`): no holder leads to one holder. The
corpus file declares no temporal property. -/
def withArrives (F : FxModel) : FxModel :=
  { F with props := match F.invs with
      | [_, .le holders _] =>
        [.leadsTo (.state (.eq holders (.intLit 0))) (.state (.eq holders (.intLit 1)))]
      | _ => [] }

/-- `FxProps` of `live` with that property: a token in flight arrives, on the substituted
model, by a `fair_exit` certificate the kernel checks. -/
theorem tokenRingLive_arrives :
    OfElabFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "live" fun F =>
      (withArrives F).props.length = 1 ∧ FxProps (withArrives F) :=
  checkElabFx_sound
    (check := fun F => (withArrives F).props.length == 1 && verifyFxPropsK (withArrives F) 100)
    (fun _ h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1, verifyFxPropsK_sound h.2⟩)
    (by native_decide)

/-- **And over every served handler** (`FxProps.transfers`): a token in flight arrives, on
the workload's states of every behaviour under a conforming handler that serves `deliver`. -/
theorem tokenRingLive_arrives_transfers :
    ∃ r, (Tr.Frontend.ofJson GenG.effectsTokenRing).fxMeaning "live" = .ok r ∧
      (withArrives r.model).props.length = 1 ∧
      ∀ (τ V : Type) (R : τ → TypedTLA.Val → Prop) (hd : Composed.Handler FxOp τ Unit) (t₀ : τ)
        (v : TypedTLA.Val × τ → V), (withArrives r.model).Conforms R hd t₀ → FxModel.Sees R v →
        ∀ b : TypedTLA.Behavior (TypedTLA.Val × τ), (withArrives r.model).Behavior hd t₀ b →
          (withArrives r.model).Served R hd v b →
          ∀ φ ∈ (withArrives r.model).props, φ.SatOn (withArrives r.model) b := by
  obtain ⟨F, hF, hn, hp⟩ := tokenRingLive_arrives
  exact ⟨F, hF, hn, fun _ _ _ _ _ _ hc hv _ hb hS => hp.transfers hc hv hb hS⟩

/-- Without the fairness of `deliver` the property is not shown: `lossy` is `live` without
it. -/
example : checkElabFx (Tr.Frontend.ofJson GenG.effectsTokenRing) "lossy"
    (fun F => (withArrives F).props.length == 1 && !verifyFxPropsK (withArrives F) 100) = true := by
  native_decide

end Pipeline.Proofs.ElabFx

#print axioms Pipeline.Proofs.ElabFx.tokenRingLiveFair
#print axioms Pipeline.Proofs.ElabFx.tokenRingLive_transfers_fair
#print axioms Pipeline.Proofs.ElabFx.tokenRingLive_needs_served
#print axioms Pipeline.Proofs.ElabFx.tokenRingLive_arrives
#print axioms Pipeline.Proofs.ElabFx.tokenRingLive_arrives_transfers
#print axioms Pipeline.Proofs.ElabFx.tokenRingBag
#print axioms Pipeline.Proofs.ElabFx.tokenRingFifo
#print axioms Pipeline.Proofs.ElabFx.tokenRingLossy
#print axioms Pipeline.Proofs.ElabFx.tokenRingLive
#print axioms Pipeline.Proofs.ElabFx.tokenRingLiveSafe
#print axioms Pipeline.Proofs.ElabFx.tokenRingBag_transfers
#print axioms Pipeline.Proofs.ElabFx.mutantsBag
#print axioms Pipeline.Proofs.ElabFx.dupUnsafe
#print axioms Pipeline.Proofs.ElabFx.dupNotConforming
#print axioms Pipeline.Proofs.ElabFx.strictBag
#print axioms Pipeline.Proofs.ElabFx.strictLossyStrands
