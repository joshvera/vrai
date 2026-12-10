import Pipeline.IR.LiveSym
import Pipeline.RefineVerify

/-!
# Refinement under weak and strong fairness, on orbit representatives

`checkRefineSym` is `checkRefine` on a tree of orbit representatives, and
`checkRefineSym_sound` gives the same verdict, `ClosedRefines M A f`: the model is safe, its
fairness is machine closed, and it refines the spec. It is an instance of `refines_rep` with
the representation relation of `checkIRSym` (`RepSym`), with the sub-action condition for
machine closure (`machineClosed_of_subAction`).

A `SymRefine` is a model, a spec and a mapping over one list of constants and one symmetry.
Each part the check reads is lowered into a context of its own (`RefCtx`, `lowerRef`): the
model, the mapping, the spec, and one context per fairness action on either side. A renaming
that the model's context allows is allowed in all of them (`Alike`).

At a representative `x` with image `u` (the mapping's value, under a symmetry), the check
evaluates, all under a symmetry: the successors of `x` and their images; the spec's successors
of `u`; the successors of `x` by each fairness action of the model, and of `u` by each of the
spec. Equivariance and agreement (`Orb.succ`, `Orb.val`) carry each to every state that `x`
represents: the mapping commutes with the renaming because it is an expression of the model.

**Steps are classified before renaming.** Whether a step `x → y` is a step of a fairness
action, and whether its image is a step of the spec's, is read at `y` itself. The rank and the
region are read at the representative of `y` (`orbitAll`: at every node a hint renames `y`
to). A step `x → π x` is an edge of `x` to itself: `NoUp` holds, and the classes of `x` whose
action takes the step must be left, which fails. So a model whose fairness needs a renaming
to close a cycle is rejected, not proved; `verifyRefineK`/`verifyRefineN` remain.

The hints (`hintsSym`: ranks from `Pipeline.Scc` on the quotient) are untrusted.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx Renaming)
open SpockIR.Val (WF rename)

/-! ### IR values as states of the shared checks -/

/-- Membership of IR values. -/
def memI (x : SpockIR.Val) (l : List SpockIR.Val) : Bool := l.any (eqI x)

theorem memI_iff {x : SpockIR.Val} {l : List SpockIR.Val} : memI x l = true ↔ x ∈ l := by
  simp only [memI, List.any_eq_true, eqI_iff]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

instance : StateEq SpockIR.Val := ⟨eqI, memI, eqI_iff, memI_iff⟩

/-! ### The contexts -/

/-- The contexts of a refinement: the model, the mapping (function 1), one per fairness action
of the model (as `next`), the spec, one per fairness action of the spec. -/
structure RefCtx where
  c : Ctx
  cF : Ctx
  cM : List Ctx
  cA : Ctx
  cB : List Ctx

/-- **What the check needs of the contexts.** -/
structure LowersRef (M A : Model) (f : Expr) (R : RefCtx) : Prop where
  model : Lowers M R.c
  map : LowersVal M.cfg f R.cF
  mapAlike : Alike R.c R.cF
  fair : ∀ (i : Nat) (a : Fair), M.fairness[i]? = some a →
    ∃ c, R.cM[i]? = some c ∧ LowersAct M.cfg a.act c ∧ Alike R.c c
  init : ∀ {l}, R.cA.initStates = .ok l → Listed (A.evA (fun _ => none) A.init) l
  next : LowersAct A.cfg A.next R.cA
  specAlike : Alike R.c R.cA
  fairA : ∀ (j : Nat) (b : Fair), A.fairness[j]? = some b →
    ∃ c, R.cB[j]? = some c ∧ LowersAct A.cfg b.act c ∧ Alike R.c c

/-- The successors of `x` in each context, when all answer. -/
def succsAll : List Ctx → SpockIR.Val → Option (List (List SpockIR.Val))
  | [], _ => some []
  | c :: cs, x => match c.successorsS x, succsAll cs x with
    | .ok l, some ls => some (l :: ls)
    | _, _ => none

theorem succsAll_get {x : SpockIR.Val} : ∀ {cs : List Ctx} {ls : List (List SpockIR.Val)},
    succsAll cs x = some ls → ∀ (i : Nat) (c : Ctx), cs[i]? = some c →
      ∃ l, ls[i]? = some l ∧ c.successorsS x = .ok l
  | [], _, _, i, c, hc => by simp at hc
  | c0 :: cs, ls, h, i, c, hc => by
    simp only [succsAll] at h
    split at h
    · next l ls' hl hls =>
      cases h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact ⟨l, rfl, hl⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hc ⊢
        exact succsAll_get hls i c hc
    · cases h

/-- Each of `ys` with the mapping's value at it, when all answer. -/
def imagesOf (cF : Ctx) : List SpockIR.Val → Option (List (SpockIR.Val × SpockIR.Val))
  | [] => some []
  | y :: ys => match valueS cF y, imagesOf cF ys with
    | .ok u, some ps => some ((y, u) :: ps)
    | _, _ => none

theorem imagesOf_spec {cF : Ctx} : ∀ {ys : List SpockIR.Val}
    {ps : List (SpockIR.Val × SpockIR.Val)}, imagesOf cF ys = some ps →
    (∀ p ∈ ps, valueS cF p.1 = .ok p.2) ∧ ∀ y ∈ ys, ∃ u, (y, u) ∈ ps
  | [], _, h => by
    simp only [imagesOf, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hp => (by cases hp), fun _ hy => (by cases hy)⟩
  | y :: ys, ps, h => by
    simp only [imagesOf] at h
    split at h
    · next u ps' hu hps =>
      cases h
      obtain ⟨h1, h2⟩ := imagesOf_spec hps
      refine ⟨fun p hp => ?_, fun z hz => ?_⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hu
        · exact h1 p hp
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨u, List.mem_cons_self⟩
        · obtain ⟨u', hu'⟩ := h2 z hz
          exact ⟨u', List.mem_cons_of_mem _ hu'⟩
    · cases h

/-! ### The check -/

/-- The untrusted part of a refinement check on representatives. -/
structure HintsSym where
  /-- Per fairness condition of the spec: whether it is enabled at the representative's image.
  Checked at every representative. -/
  en : SpockIR.Val → List Bool
  /-- Per fairness condition of the spec, the rank of each representative. Not checked: any
  rank is sound. -/
  rk : Nat → SpockIR.Val → List Nat
  /-- A bound on the ranks' lengths. -/
  depth : Nat

/-- At a node `x'` of the orbit of a move's target `y`, for the spec's condition `j` (`b`) and
a source of rank `r`: `x'` is outside the region, or its rank is not above `r` and a step to
`y` of the action that tags a class of the source leaves the class. -/
def edgeOK (fairM : List Fair) (h : HintsSym) (cs : List (List SpockIR.Val)) (j : Nat)
    (b : Fair) (r : List Nat) (y x' : SpockIR.Val) : Bool :=
  !(b.strong || (h.en x').getD j false) ||
    (let r' := h.rk j x'
     noUpB r' r && (List.range r.length).all (leaveB fairM.length cs r r' y))

/-- The `ExitRep` obligations of the spec's condition `j` (`b`, with successors `bl` at the
image `u` of `x`) at the representative `x`, whose moves are `ms`, each with its image. -/
def obAtSym (fairM : List Fair) (tbls : List Table) (t : ITree) (h : HintsSym)
    (cs : List (List SpockIR.Val)) (x u : SpockIR.Val)
    (ms : List (SpockIR.Val × SpockIR.Val)) (j : Nat) (b : Fair) (bl : List SpockIR.Val) : Bool :=
  let en := enabledIn bl u
  !(b.strong || en) ||
    (let r := h.rk j x
     decide (0 < r.length) && decide (r.length ≤ h.depth) &&
     (List.range r.length).all (levelB fairM cs (!b.strong || en) r x) &&
     ms.all fun p =>
       (memI p.2 bl && !eqI p.2 u) || orbitAll tbls t (edgeOK fairM h cs j b r p.1) p.1)

/-- What `checkRefineSym` checks at one representative. -/
def refineAtSym (fairM fairA : List Fair) (R : RefCtx) (tbls : List Table) (t : ITree)
    (h : HintsSym) (x : SpockIR.Val) : Bool :=
  match valueS R.cF x, R.c.successorsS x, succsAll R.cM x with
  | .ok u, .ok nx, some cs =>
    match R.cA.successorsS u, succsAll R.cB u, imagesOf R.cF nx with
    | .ok an, some bs, some ps =>
      ps.all (fun p => eqI p.2 u || memI p.2 an) &&
      decide (h.en x = bs.map (enabledIn · u)) &&
      ((List.range fairA.length).all fun j =>
        match fairA[j]?, bs[j]? with
        | some b, some bl =>
          obAtSym fairM tbls t h cs x u (ps.filter fun p => !eqI p.1 x) j b bl
        | _, _ => false) &&
      subB nx cs x
    | _, _, _ => false
  | _, _, _ => false

/-- The images of the initial states are initial states of the spec. -/
def refineInitSym (R : RefCtx) : Bool :=
  match R.c.initStatesS, R.cA.initStatesS with
  | .ok l, .ok ai => l.all fun y => match valueS R.cF y with
    | .ok u => memI u ai
    | .error _ => false
  | _, _ => false

/-- `checkIRSym` on `t`; initial states map to initial states of the spec; `refineAtSym` at
every representative, which includes the sub-action condition of the model's fairness. -/
def checkRefineSym (fairM fairA : List Fair) (R : RefCtx) (tbls : List Table) (t : ITree)
    (h : HintsSym) : Bool :=
  checkIRSym R.c tbls t && refineInitSym R && t.all (refineAtSym fairM fairA R tbls t h)

/-! ### Soundness -/

section Sound

variable {M A : Model} {f : Expr} {R : RefCtx} {tbls : List Table} {t : ITree} {h : HintsSym}
  {fairM fairA : List Fair}

/-- What `refineAtSym` found and checked at a representative. -/
structure Node (fairM fairA : List Fair) (R : RefCtx) (tbls : List Table) (t : ITree)
    (h : HintsSym) (x : SpockIR.Val) where
  u : SpockIR.Val
  nx : List SpockIR.Val
  cs : List (List SpockIR.Val)
  an : List SpockIR.Val
  bs : List (List SpockIR.Val)
  ps : List (SpockIR.Val × SpockIR.Val)
  hu : valueS R.cF x = .ok u
  hnx : R.c.successorsS x = .ok nx
  hcs : succsAll R.cM x = some cs
  han : R.cA.successorsS u = .ok an
  hbs : succsAll R.cB u = some bs
  hps : imagesOf R.cF nx = some ps
  step : ∀ p ∈ ps, p.2 = u ∨ p.2 ∈ an
  en : h.en x = bs.map (enabledIn · u)
  ob : ∀ (j : Nat) (b : Fair), fairA[j]? = some b → ∃ bl, bs[j]? = some bl ∧
    obAtSym fairM tbls t h cs x u (ps.filter fun p => !eqI p.1 x) j b bl = true
  sub : subB nx cs x = true

theorem refineAtSym_node {x : SpockIR.Val} (hc : refineAtSym fairM fairA R tbls t h x = true) :
    Nonempty (Node fairM fairA R tbls t h x) := by
  unfold refineAtSym at hc
  split at hc
  · next u nx cs hu hnx hcs =>
    split at hc
    · next an bs ps han hbs hps =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_range] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      refine ⟨⟨u, nx, cs, an, bs, ps, hu, hnx, hcs, han, hbs, hps, fun p hp => ?_, h2,
        fun j b hb => ?_, h4⟩⟩
      · rcases h1 p hp with e | e
        · exact Or.inl (eqI_iff.1 e)
        · exact Or.inr (memI_iff.1 e)
      · have := h3 j (List.getElem?_eq_some_iff.1 hb).1
        rw [hb] at this
        cases hbl : bs[j]? with
        | none => rw [hbl] at this; cases this
        | some bl => rw [hbl] at this; exact ⟨bl, rfl, this⟩
    · cases hc
  · cases hc

/-- `obAtSym` in the region, taken apart. -/
theorem obAtSym_spec {cs : List (List SpockIR.Val)} {x u : SpockIR.Val}
    {ms : List (SpockIR.Val × SpockIR.Val)} {j : Nat} {b : Fair} {bl : List SpockIR.Val}
    (hin : (b.strong || enabledIn bl u) = true)
    (ho : obAtSym fairM tbls t h cs x u ms j b bl = true) :
    0 < (h.rk j x).length ∧ (h.rk j x).length ≤ h.depth ∧
    (∀ d, d < (h.rk j x).length →
      levelB fairM cs (!b.strong || enabledIn bl u) (h.rk j x) x d = true) ∧
    ∀ p ∈ ms, (p.2 ∈ bl ∧ p.2 ≠ u) ∨
      orbitAll tbls t (edgeOK fairM h cs j b (h.rk j x) p.1) p.1 = true := by
  simp only [obAtSym, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at ho
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
  refine ⟨h1, h2, h3, fun p hp => ?_⟩
  rcases h4 p hp with ⟨hm, hne⟩ | hgood
  · exact Or.inl ⟨memI_iff.1 hm, eqI_false.1 hne⟩
  · exact Or.inr hgood

/-- The mapping at a represented state: it evaluates, and its value is represented by the
mapping's value at the representative, under the same renaming. -/
theorem Orb.img (hR : LowersRef M A f R) {g : Renaming} {s : Val} {x u : SpockIR.Val}
    (o : Orb R.c g s x) (hu : valueS R.cF x = .ok u) :
    M.ev (Model.env s) f = .ok (mapAt M f s) ∧ Orb R.c g (mapAt M f s) u := by
  obtain ⟨hw, v, hv, hc, e⟩ := (o.to hR.mapAlike).val hR.map hu
  have : mapAt M f s = v := by unfold mapAt; rw [hv]
  rw [this]
  exact ⟨hv, hc, hw, o.ok, e⟩

/-- A fairness action at a represented state, from its successors `l` at the representative in
the action's context: it is enabled when `l` has a move, and its steps are the members of
`l`. -/
theorem Orb.fair {M₀ : Model} {c c' : Ctx} {a : Action} {g : Renaming} {s : Val}
    {x : SpockIR.Val} {l : List SpockIR.Val} (o : Orb c g s x) (ha : LowersAct M₀.cfg a c')
    (hA : Alike c c') (hl : c'.successorsS x = .ok l) :
    (Enabled (M₀.Act a) s ↔ enabledIn l x = true) ∧
    ∀ {s' : Val} {y : SpockIR.Val}, Canon s' → WF y → enc s' = y.rename g →
      (M₀.Act a s s' ↔ y ∈ l) :=
  ⟨by rw [enabledIn_true]; exact (o.to hA).enabled_iff ha hl,
    fun hs' hy e => (o.to hA).step_iff ha hl hs' hy e⟩

/-- **A tree of representatives with hints that pass proves the refinement**, with safety and
machine closure. -/
theorem checkRefineSym_sound (hR : LowersRef M A f R)
    (hc : checkRefineSym M.fairness A.fairness R tbls t h = true) : ClosedRefines M A f := by
  simp only [checkRefineSym, Bool.and_eq_true] at hc
  obtain ⟨⟨hT, hI⟩, hAll⟩ := hc
  obtain ⟨hH, hInit, hReach, hStep⟩ := checkIRSym_reach hR.model hT
  have node : ∀ x, x ∈ t.toList → Node M.fairness A.fairness R tbls t h x := fun x hx =>
    Classical.choice (refineAtSym_node (Tree.all_sound hAll x hx))
  -- A fairness action of the model at a represented state.
  have fairM : ∀ {s : Val} {x : SpockIR.Val} {g : Renaming} (o : Orb R.c g s x)
      (nd : Node M.fairness A.fairness R tbls t h x) {i : Nat} {a : Fair},
      M.fairness[i]? = some a → ∃ l, nd.cs[i]? = some l ∧
        (Enabled (M.Act a.act) s ↔ enabledIn l x = true) ∧
        ∀ {s' : Val} {y : SpockIR.Val}, Canon s' → WF y → enc s' = y.rename g →
          (M.Act a.act s s' ↔ y ∈ l) := by
    intro s x g o nd i a ha
    obtain ⟨c', hc', hLa, hAl⟩ := hR.fair i a ha
    obtain ⟨l, hl, hs⟩ := succsAll_get nd.hcs i c' hc'
    exact ⟨l, hl, o.fair hLa hAl hs⟩
  -- A fairness action of the spec at the image of a represented state.
  have fairA : ∀ {s : Val} {x : SpockIR.Val} {g : Renaming} (o : Orb R.c g s x)
      (nd : Node M.fairness A.fairness R tbls t h x) {j : Nat} {b : Fair},
      A.fairness[j]? = some b → ∃ bl, nd.bs[j]? = some bl ∧
        (Enabled (A.Act b.act) (mapAt M f s) ↔ enabledIn bl nd.u = true) ∧
        ∀ {s' : Val} {y u' : SpockIR.Val}, Orb R.c g s' y → valueS R.cF y = .ok u' →
          (A.Act b.act (mapAt M f s) (mapAt M f s') ↔ u' ∈ bl) := by
    intro s x g o nd j b hb
    obtain ⟨c', hc', hLb, hAl⟩ := hR.fairA j b hb
    obtain ⟨bl, hbl, hs⟩ := succsAll_get nd.hbs j c' hc'
    have oi := (o.img hR nd.hu).2
    refine ⟨bl, hbl, (oi.fair hLb hAl hs).1, fun o' hu' => ?_⟩
    have oi' := (o'.img hR hu').2
    exact (oi.fair hLb hAl hs).2 oi'.canon oi'.wf oi'.eq
  have hfb : ∀ σ, M.FairBehavior σ → A.FairBehavior (fun k => mapAt M f (σ k)) := by
    intro σ hσ
    refine refines_rep (X := SpockIR.Val) (R := RepSym R.c) (T := (· ∈ t.toList)) ?_ ?_ ?_ σ hσ
    · intro s hs
      refine ⟨?_, hInit s hs⟩
      unfold refineInitSym at hI
      split at hI
      · next l ai hl hai =>
        obtain ⟨-, h2, -⟩ := hR.model.init (SpockIR.initStatesS_ok hl)
        obtain ⟨hcs, hm⟩ := h2 s hs
        have hy := List.all_eq_true.1 hI _ hm
        split at hy
        · next u hu =>
          obtain ⟨v, hv, hcv, e⟩ := hR.map.val hcs (valueS_ok hu)
          obtain ⟨-, k2, k3⟩ := hR.init (SpockIR.initStatesS_ok hai)
          obtain ⟨a0, ha0, e0⟩ := k3 u (memI_iff.1 hy)
          have : mapAt M f s = a0 := by
            unfold mapAt Model.ev; rw [hv]; exact enc_inj hcv (k2 a0 ha0).1 (e.trans e0.symm)
          rw [this]; exact ha0
        · cases hy
      · cases hI
    · intro s x s' hx hxt hn
      obtain ⟨g, o⟩ := repSym_iff.1 hx
      have nd := node x hxt
      obtain ⟨hw, h1, -⟩ := o.succ hR.model.act nd.hnx
      obtain ⟨hc', y, hy, e⟩ := h1 s' hn
      obtain ⟨u', hp⟩ := (imagesOf_spec nd.hps).2 y hy
      have hu' := (imagesOf_spec nd.hps).1 _ hp
      have oi := (o.img hR nd.hu).2
      have oi' := ((Orb.mk hc' (hw y hy) o.ok e).img hR hu').2
      refine ⟨?_, hStep s x s' hx hxt hn⟩
      rcases nd.step _ hp with e' | hm
      · exact Or.inr (enc_inj oi'.canon oi.canon (by rw [oi'.eq, oi.eq]; exact congrArg _ e'))
      · exact Or.inl
          (((oi.to hR.specAlike).step_iff hR.next nd.han oi'.canon oi'.wf oi'.eq).2 hm)
    · intro b' hb'
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hbm
      have hbj : A.fairness[j]? = some A.fairness[j] := List.getElem?_eq_getElem hj
      generalize A.fairness[j] = b at hbj
      -- In the region, the hint of enabledness is `true`.
      have inU : ∀ {s : Val} {x : SpockIR.Val} {g : Renaming} (o : Orb R.c g s x)
          (nd : Node M.fairness A.fairness R tbls t h x) {bl : List SpockIR.Val},
          nd.bs[j]? = some bl → ObU (b.on A) (mapAt M f) s →
          (b.strong || enabledIn bl nd.u) = true := by
        intro s x g o nd bl hbl hu
        obtain ⟨bl', hbl', hen, -⟩ := fairA o nd hbj
        rw [hbl] at hbl'; cases hbl'
        rcases hu with hu | hu
        · simp [show b.strong = true from hu]
        · simp [hen.1 hu]
      refine ⟨{ depth := h.depth, rk := h.rk j, tag := tagOf M.fairness.length,
                level := ?_, step := ?_ }⟩
      · intro s x hx hxt hu
        obtain ⟨g, o⟩ := repSym_iff.1 hx
        have nd := node x hxt
        obtain ⟨bl, hbl, hen, -⟩ := fairA o nd hbj
        obtain ⟨bl', hbl', hob⟩ := nd.ob j b hbj
        rw [hbl] at hbl'; cases hbl'
        obtain ⟨h1, h2, h3, -⟩ := obAtSym_spec (inU o nd hbl hu) hob
        refine ⟨h1, h2, fun d hd => ?_⟩
        have hl := levelB_sound (h3 d hd)
        show LevelOK M.Fairness (ObRec (b.on A) (mapAt M f)) (tagOf M.fairness.length) (h.rk j x) s d
        unfold LevelOK
        cases htag : tagOf M.fairness.length ((h.rk j x).take (d + 1)) with
        | dead =>
          rw [htag] at hl
          refine ⟨hl.1, ?_⟩
          rintro (hr | hr)
          · have hs : b.strong = false := hr
            simp [hs] at hl
          · simp [hen.1 hr] at hl
        | fair i =>
          rw [htag] at hl
          obtain ⟨a, l, ha, hl', hif⟩ := hl
          obtain ⟨l2, hl2, hena, -⟩ := fairM o nd ha
          rw [hl'] at hl2; cases hl2
          refine ⟨a.on M, by simp [Model.Fairness, List.getElem?_map, ha], ?_⟩
          by_cases hd' : d + 1 = (h.rk j x).length
          · simp only [hd', ↓reduceIte] at hif ⊢
            exact hena.2 hif
          · simp only [hd', ↓reduceIte] at hif ⊢
            exact ⟨hif.1, fun he => by rw [hena.1 he] at hif; exact Bool.noConfusion hif.2⟩
      · intro s x s' hx hxt hu hu' hn hne hedge
        obtain ⟨g, o⟩ := repSym_iff.1 hx
        have nd := node x hxt
        obtain ⟨hw, h1, -⟩ := o.succ hR.model.act nd.hnx
        obtain ⟨hc', y, hy, e⟩ := h1 s' hn
        have hyx : y ≠ x := fun hh => hne (enc_inj hc' o.canon (by rw [e, hh, o.eq]))
        obtain ⟨u', hp⟩ := (imagesOf_spec nd.hps).2 y hy
        have hu'v := (imagesOf_spec nd.hps).1 _ hp
        have o' : Orb R.c g s' y := ⟨hc', hw y hy, o.ok, e⟩
        obtain ⟨bl, hbl, -, hstepb⟩ := fairA o nd hbj
        obtain ⟨bl', hbl', hob⟩ := nd.ob j b hbj
        rw [hbl] at hbl'; cases hbl'
        obtain ⟨-, -, -, h4⟩ := obAtSym_spec (inU o nd hbl hu) hob
        have hpm : (y, u') ∈ nd.ps.filter fun p => !eqI p.1 x :=
          List.mem_filter.2 ⟨hp, by simp [eqI_false.2 hyx]⟩
        rcases h4 _ hpm with ⟨hm, hneu⟩ | hgood
        · exfalso
          apply hedge
          refine ⟨(hstepb o' hu'v).2 hm, fun he => hneu ?_⟩
          have oi := (o.img hR nd.hu).2
          have oi' := (o'.img hR hu'v).2
          exact rename_inj oi'.wf oi.wf (by rw [← oi'.eq, ← oi.eq, he])
        · obtain ⟨x', hr, hx', hok⟩ := orbitAll_sound hH (hw y hy) hgood o.ok hc' e
          obtain ⟨g', o2⟩ := repSym_iff.1 hr
          have nd' := node x' hx'
          obtain ⟨bl2, hbl2, -, -⟩ := fairA o2 nd' hbj
          have hen' : (b.strong || (h.en x').getD j false) = true := by
            rw [nd'.en, List.getD_eq_getElem?_getD, List.getElem?_map, hbl2]
            exact inU o2 nd' hbl2 hu'
          simp only [edgeOK, hen', Bool.not_true, Bool.false_or, Bool.and_eq_true,
            List.all_eq_true, List.mem_range] at hok
          refine ⟨x', hr, hx', noUpB_sound hok.1, fun d i a hd htag ha hact => ?_⟩
          simp only [Model.Fairness, List.getElem?_map] at ha
          cases hfa : M.fairness[i]? with
          | none => rw [hfa] at ha; cases ha
          | some a' =>
            rw [hfa] at ha
            simp only [Option.map_some, Option.some.injEq] at ha
            subst ha
            obtain ⟨l, hl, -, hmem⟩ := fairM o nd hfa
            exact leaveB_sound (hok.2 d hd) htag hl ((hmem hc' (hw y hy) e).1 hact)
  refine ⟨checkIRSym_sound hR.model hT,
    machineClosed_of_subAction fun s hs a ha he => ?_, fun σ hσ => ?_⟩
  · obtain ⟨x, hx, hxt⟩ := hReach s hs
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    have nd := node x hxt
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha0
    obtain ⟨l, hl, hen, hmem⟩ := fairM o nd (List.getElem?_eq_getElem hi)
    obtain ⟨v, hv, hne, hvn⟩ :=
      subB_iff.1 nd.sub l (List.mem_of_getElem? hl) (enabledIn_true.1 (hen.1 he))
    obtain ⟨hw, -, h2⟩ := o.succ hR.model.act nd.hnx
    obtain ⟨s', hn, hc', e⟩ := h2 v hvn
    exact ⟨s', ⟨(hmem hc' (hw v hvn) e).2 hv,
      fun hh => hne (rename_inj (hw v hvn) o.wf (by rw [← e, hh, o.eq]))⟩, hn⟩
  · refine ⟨fun k => mapAt M f (σ k), fun k => ?_, hfb σ hσ⟩
    obtain ⟨x, hx, hxt⟩ := hReach _ (reachable_of_behavior hσ.1 hσ.2.1 k)
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    exact (o.img hR (node x hxt).hu).1

end Sound

end Pipeline.IR
