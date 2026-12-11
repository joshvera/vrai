import Pipeline.FxCommit
import Pipeline.Verify
import Pipeline.RefineVerify
import Pipeline.Replay

/-!
# Verdicts about a model with effects

`FxSafe F` and `FxRefines F A f` are what a checked effect model states: the syntactic
hypotheses of the link (`F.wfB`), the verdict about the handler-substituted model
(`Safe F.subst`, `ClosedRefines F.subst A (fxMap f)`), and the commit rule at its reachable
states (`F.Committed`). `verifyFxK`/`verifyFxN` and `verifyFxRefineK`/`verifyFxRefineN`
decide them in one closed term, with the search inside, as `verifyK` does.

`FxSafe.transfers` and `FxRefines.transfers` state what the verdict gives for another
handler; the theorems are `FxModel.safe_subst` and `FxModel.refines_subst`. They are the
safety part. The liveness part, for a driver that serves the model's fairness actions, is
`Pipeline/FxLive.lean`.
-/

namespace Pipeline

open TypedTLA Composed

/-- **A model with effects is safe**: its handler-substituted model is, the link's syntactic
hypotheses hold, and no reachable state breaks the commit rule. -/
structure FxSafe (F : FxModel) : Prop where
  wf : F.wfB = true
  safe : Safe F.subst
  committed : F.Committed

/-- **A model with effects refines `A` through `f`**, a mapping of the workload's state. -/
structure FxRefines (F : FxModel) (A : Model) (f : Expr) : Prop where
  wf : F.wfB = true
  refines : ClosedRefines F.subst A (fxMap f)
  committed : F.Committed

/-- The checks of an effect model on a tree of its substituted model's states. -/
def fxOn (F : FxModel) (t : VTree) : Bool :=
  F.wfB && checkTree F.subst t && t.all fun s => !F.strandsAt s

theorem fxOn_sound {F : FxModel} {t : VTree} (h : fxOn F t = true) : FxSafe F := by
  simp only [fxOn, Bool.and_eq_true] at h
  obtain ⟨⟨hw, hT⟩, hC⟩ := h
  refine ⟨hw, checkTree_sound _ _ hT, F.committed_of_check hw fun s hs => ?_⟩
  have := VTree.all_sound hC s (checkTree_reach hT s hs)
  simpa using this

/-- Search and check, for the kernel. -/
def verifyFxK (F : FxModel) (fuel : Nat := 1000) : Bool := fxOn F (SearchK.search F.subst fuel)

/-- Search and check, for the compiler. -/
def verifyFxN (F : FxModel) : Bool :=
  match searchSorted F.subst with
  | .ok S => fxOn F (Tree.ofList S)
  | .error _ => false

theorem verifyFxK_sound {F : FxModel} {fuel : Nat} (h : verifyFxK F fuel = true) : FxSafe F :=
  fxOn_sound h

theorem verifyFxN_sound {F : FxModel} (h : verifyFxN F = true) : FxSafe F := by
  unfold verifyFxN at h
  split at h
  · exact fxOn_sound h
  · cases h

/-- Refinement of an effect model, for the kernel. -/
def verifyFxRefineK (F : FxModel) (A : Model) (f : Expr) (fuel : Nat := 1000) : Bool :=
  let t := SearchK.search F.subst fuel
  fxOn F t && refineOn F.subst A (fxMap f) t.toList t

/-- Refinement of an effect model, for the compiler. -/
def verifyFxRefineN (F : FxModel) (A : Model) (f : Expr) : Bool :=
  match searchSorted F.subst with
  | .ok S => fxOn F (Tree.ofList S) && refineOn F.subst A (fxMap f) S (Tree.ofList S)
  | .error _ => false

theorem verifyFxRefineK_sound {F : FxModel} {A : Model} {f : Expr} {fuel : Nat}
    (h : verifyFxRefineK F A f fuel = true) : FxRefines F A f := by
  simp only [verifyFxRefineK, Bool.and_eq_true] at h
  have hs := fxOn_sound h.1
  exact ⟨hs.wf, checkRefine_sound h.2, hs.committed⟩

theorem verifyFxRefineN_sound {F : FxModel} {A : Model} {f : Expr}
    (h : verifyFxRefineN F A f = true) : FxRefines F A f := by
  unfold verifyFxRefineN at h
  split at h
  · simp only [Bool.and_eq_true] at h
    have hs := fxOn_sound h.1
    exact ⟨hs.wf, checkRefine_sound h.2, hs.committed⟩
  · cases h

/-- **What a safety verdict gives for another handler.** For every handler `h`, over any
state type, that conforms to the model's (`F.Conforms`: the model's handler simulates it on
good outcomes), every invariant of the workload holds at every state of every behaviour of
the model with its interface bound to `h`. -/
theorem FxSafe.transfers {F : FxModel} (hF : FxSafe F) {τ : Type} {R : τ → Val → Prop}
    {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) :
    ∀ k, ∀ φ ∈ F.invs, evalM F.cfg .empty (Model.env (b k).1) φ = .ok (.bool true) :=
  F.safe_subst hF.wf hF.safe hc hb

/-- The verdict is about something: the model has a behaviour under its own handler, and
that handler conforms. -/
theorem FxSafe.nonvacuous {F : FxModel} (hF : FxSafe F) :
    F.Conforms Eq (hdOf F.cfg F.ops) pre ∧ ∃ b, F.Behavior (hdOf F.cfg F.ops) pre b := by
  refine ⟨F.conforms_self, ?_⟩
  obtain ⟨s, hs⟩ := hF.safe.1.2.2
  obtain ⟨b, hb, -⟩ := F.subst_behavior_split hF.wf (σ := fun _ => s) hs fun _ => .inr rfl
  exact ⟨b, hb⟩

/-- **What a refinement verdict gives for another handler**: its safety part. Every finite
prefix of a behaviour under a conforming handler maps to a prefix of a fair behaviour of the
spec. -/
theorem FxRefines.transfers {F : FxModel} {A : Model} {f : Expr} (hF : FxRefines F A f)
    {τ : Type} {R : τ → Val → Prop} {h : Handler FxOp τ Unit} {t₀ : τ} (hc : F.Conforms R h t₀)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) (n : Nat) :
    ∃ α : TypedTLA.Behavior Val, A.FairBehavior α ∧
      ∀ k, k ≤ n → evalM F.cfg .empty (Model.env (b k).1) f = .ok (α k) :=
  F.refines_subst hF.wf hF.refines hc hb n

theorem FxRefines.safe {F : FxModel} {A : Model} {f : Expr} (hF : FxRefines F A f) : FxSafe F :=
  ⟨hF.wf, hF.refines.1, hF.committed⟩

/-- A trace is a prefix of a behaviour: one that stutters at the trace's last state. -/
theorem isTrace_behavior {M : Model} : ∀ {tr : List Val}, IsTrace M tr →
    ∃ σ : TypedTLA.Behavior Val, M.Init (σ 0) ∧ NextOrStutter M.Next σ ∧
      ∃ k, tr.head? = some (σ k)
  | [], h => h.elim
  | [s], h => ⟨fun _ => s, h, fun _ => .inr rfl, 0, rfl⟩
  | s :: t :: rest, h => by
    obtain ⟨σ, h0, hN, k, hk⟩ := isTrace_behavior h.1
    have hk' : σ k = t := by simpa using hk.symm
    refine ⟨fun i => if i ≤ k then σ i else s, by simpa using h0, fun i => ?_, k + 1,
      by simp only [List.head?_cons, Nat.not_succ_le_self, ↓reduceIte]⟩
    by_cases h1 : i + 1 ≤ k
    · have h2 : i ≤ k := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hN i
    · by_cases h2 : i ≤ k
      · have : i = k := by omega
        subst this
        simp only [h1, h2, ↓reduceIte]
        exact .inl (hk' ▸ h.2)
      · simp only [h1, h2, ↓reduceIte]
        exact .inr trivial


/-! ## Refutations -/

/-- A trace of the substituted model to a state that breaks the commit rule. -/
def strandedB (F : FxModel) (fuel : Nat := 1000) : Bool :=
  let tr := findWhere F.subst F.strandsAt fuel
  F.wfB && isTraceB F.subst tr && match tr.head? with
    | some s => F.strandsAt s
    | none => false

/-- **The commit rule refuted**: at a reachable state a run of `next` performs an operation
and cannot finish. -/
theorem strandedB_sound {F : FxModel} {fuel : Nat} (h : strandedB F fuel = true) :
    ¬ F.Committed := by
  simp only [strandedB, Bool.and_eq_true] at h
  obtain ⟨⟨hw, ht⟩, hs⟩ := h
  intro hC
  split at hs
  · next s hh =>
    have hr := head_reachable (isTraceB_sound ht) hh
    cases s with
    | pair d c => exact hC d c hr ((F.strandsAt_iff hw d c).1 hs)
    | _ => simp [FxModel.strandsAt] at hs
  · cases hs

/-- A trace of the workload of `F` over the handler `H` to a state where an invariant of the
workload is false. -/
def notConformsB (F : FxModel) (H : Ops) (fuel : Nat := 1000) : Bool :=
  let G : FxModel := { F with ops := H }
  G.wfB && (List.range F.invs.length).any (replayInv G.subst (findBad G.subst fuel))

/-- **A handler shown not to conform.** `F` is safe, and its workload over the handler `H`
reaches a state where one of its invariants is false. Then `H` conforms to the handler of `F`
under no relation: this is `FxSafe.transfers` read backwards, on a trace the kernel replays. -/
theorem notConformsB_sound {F : FxModel} {H : Ops} {fuel : Nat} (hF : FxSafe F)
    (h : notConformsB F H fuel = true) (R : Val → Val → Prop) :
    ¬ F.Conforms R (hdOf F.cfg H) pre := by
  simp only [notConformsB, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨hw, i, hi, hv⟩ := h
  intro hc
  obtain ⟨ht, s, φ, hs, hφ, he⟩ := replay_violation hv
  obtain ⟨σ, h0, hN, k, hk⟩ := isTrace_behavior ht
  obtain ⟨b, hb, hσ⟩ := FxModel.subst_behavior_split { F with ops := H } hw h0 hN
  have hb' : F.Behavior (hdOf F.cfg H) pre b := hb
  have hφ' : φ = fxMap (F.invs[i]'hi) := by
    have : ({ F with ops := H } : FxModel).subst.invs = F.invs.map fxMap ++ F.hinvs.map fxMapH :=
      rfl
    rw [this, List.getElem?_append_left (by simpa using hi)] at hφ
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi] using hφ.symm
  have hT := hF.transfers hc hb' k (F.invs[i]'hi) (List.getElem_mem hi)
  have hsk : s = .pair (b k).1 (b k).2 := by
    have : some s = some (σ k) := hs ▸ hk
    injection this with this
    rw [this, hσ k]; rfl
  rw [hsk, hφ'] at he
  have he' : evalM F.cfg .empty (Model.env (b k).1) (F.invs[i]'hi) = .ok (.bool false) :=
    (FxModel.fxMap_eval (F.invs[i]'hi) (b k).1 (b k).2).symm.trans he
  rw [hT] at he'
  cases he'

end Pipeline
