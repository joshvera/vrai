import Cert.NodeCert
/-
Certificates over a symmetry-reduced graph. A model checker that keeps one state per orbit
of a finite group of renamings emits a quotient certificate (`QCert`): the node fields of
`LCert`, plus, per initial state, the renaming that maps its node to it, and per edge the
renaming `π` that maps the actual successor to the target node's state. Fairness instances
are read through `π` along each edge: the ranking of instance `i` at the source is compared
with the ranking of instance `π • i` at the target, renamed back by `π⁻¹`. This is the
annotated quotient of Emerson and Sistla (1997), stated for ranking certificates. The naive
rule, which reads each instance as itself, is unsound (`nl_naive_accepts`).

Two checks, one meaning. `Ren.expand` is the orbit unfolding: node `(n, g)` has state
`g • st n`. It is a function of the quotient, never stored.
- `Ren.ucheck` runs `LiveOracle.check` on the unfolding, node by node: the generic check
  keeps quotient memory, at least unreduced time (`|Q|·|G|` nodes). Sound with no hypothesis
  on the renamings (`refines_unfolded`). The Spock instance is `SpockSym.certifyQ`, whose
  totality check stores the unfolded states (unreduced memory in the checker).
- `qcheck` checks only the representatives. It implies `ucheck` when the oracle is
  equivariant on a domain that holds the certificate (`LiveSymOn`, `LiveSymOn.expand_check`).
  `LiveSym` is the case of the whole type (`LiveSym.toOn`): its hypotheses quantify over all
  states. For Spock's values (sets and maps are sorted lists) renaming is a group action on
  well-formed values only, and the oracle is equivariant where the evaluator under a symmetry
  answers; that instance of `LiveSymOn` is `QFile.symS` (`Cert/SpockSymFair.lean`), and its
  check `certifyQS`.
Std only, Lean 4.36.
-/

set_option linter.unusedSectionVars false

namespace LeslieSim

universe u v w x y z

theorem getD_eq_get {α : Type u} {L : List α} {j : Nat} (d : α) (h : j < L.length) :
    L.getD j d = L[j] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A finite group of renamings, listed (duplicates are harmless). Only the laws its actions
    satisfy (`GLaws`) are used, so `mul`, `inv` and `one` need no laws of their own; `one` is
    only a default for decoding node numbers. -/
structure Grp where
  G : Type z
  [deq : DecidableEq G]
  one : G
  mul : G → G → G
  inv : G → G
  elems : List G
  mem : ∀ g, g ∈ elems

attribute [instance] Grp.deq

/-- The laws of an action of `Γ` on `X`. -/
structure GLaws (Γ : Grp.{z}) {X : Type u} (act : Γ.G → X → X) : Prop where
  mul : ∀ g h a, act (Γ.mul g h) a = act g (act h a)
  inv_l : ∀ g a, act (Γ.inv g) (act g a) = a
  inv_r : ∀ g a, act g (act (Γ.inv g) a) = a

namespace GLaws
variable {Γ : Grp.{z}} {X : Type u} {act : Γ.G → X → X} (A : GLaws Γ act)
include A

theorem inj {g : Γ.G} {a b : X} (h : act g a = act g b) : a = b := by
  rw [← A.inv_l g a, h, A.inv_l]

theorem act_eq_iff {g : Γ.G} {a b : X} : act g a = act g b ↔ a = b :=
  ⟨A.inj, fun h => h ▸ rfl⟩

/-- `(g π⁻¹)⁻¹ • a = π • g⁻¹ • a`. -/
theorem inv_mul_inv (g p : Γ.G) (a : X) :
    act (Γ.inv (Γ.mul g (Γ.inv p))) a = act p (act (Γ.inv g) a) := by
  have h1 := A.inv_r (Γ.mul g (Γ.inv p)) a
  rw [A.mul] at h1
  have h2 : act (Γ.inv g) a = act (Γ.inv p) (act (Γ.inv (Γ.mul g (Γ.inv p))) a) := by
    have h3 := congrArg (act (Γ.inv g)) h1
    rw [A.inv_l] at h3
    exact h3.symm
  rw [h2, A.inv_r]

end GLaws

/-! ### Renaming level lists -/

/-- Rename the helpers named by a level list. -/
def mapLv {κ : Type y} (f : κ → κ) (L : List (Level κ)) : List (Level κ) :=
  L.map fun l => (l.1, l.2.map f)

section Levels
variable {κ : Type y} [DecidableEq κ]

omit [DecidableEq κ] in
theorem level_map_eq {f : κ → κ} (hf : ∀ a b, f a = f b → a = b) {a b : Level κ} :
    ((a.1, a.2.map f) : Level κ) = (b.1, b.2.map f) ↔ a = b := by
  obtain ⟨r, o⟩ := a
  obtain ⟨r', o'⟩ := b
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases o <;> cases o' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at h2 ⊢
    rw [hf _ _ h2]
  · intro h; rw [h]

theorem edgeLex_map {f : κ → κ} (hf : ∀ a b, f a = f b → a = b) (hb : κ → Bool) :
    ∀ (L L' : List (Level κ)),
      edgeLex hb (mapLv f L) (mapLv f L') = edgeLex (fun k => hb (f k)) L L'
  | [], _ => by simp [mapLv, edgeLex]
  | _ :: _, [] => by simp [mapLv, edgeLex]
  | a :: L, b :: L' => by
    have ih := edgeLex_map hf hb L L'
    simp only [mapLv, List.map_cons] at ih ⊢
    simp only [edgeLex]
    by_cases hab : a = b
    · subst hab
      obtain ⟨r, o⟩ := a
      cases o <;> simp [ih]
    · have : ¬ ((a.1, a.2.map f) : Level κ) = (b.1, b.2.map f) :=
        fun h => hab ((level_map_eq hf).mp h)
      simp [hab, this]

omit [DecidableEq κ] in
theorem lvOK_map {f : κ → κ} (sf en : κ → Bool) (q : Bool) :
    ∀ (a : Level κ) (L : List (Level κ)),
      lvOK sf en q (a.1, a.2.map f) (mapLv f L) =
        lvOK (fun k => sf (f k)) (fun k => en (f k)) q a L
  | (_, some k), [] => by simp [mapLv, lvOK]
  | (_, none), [] => by simp [mapLv, lvOK]
  | (_, some k), b :: L => by
    have := lvOK_map (f := f) sf en q b L
    simp only [mapLv, List.map_cons, Option.map_some, lvOK] at this ⊢
    rw [this]
  | (_, none), b :: L => by simp [mapLv, lvOK]

omit [DecidableEq κ] in
theorem lvOKl_map {f : κ → κ} (sf en : κ → Bool) (q : Bool) (L : List (Level κ)) :
    lvOKl sf en q (mapLv f L) = lvOKl (fun k => sf (f k)) (fun k => en (f k)) q L := by
  cases L with
  | nil => simp [mapLv, lvOKl]
  | cons a L => simpa [mapLv, lvOKl] using lvOK_map (f := f) sf en q a L

omit [DecidableEq κ] in
theorem mapLv_comp (f g : κ → κ) (L : List (Level κ)) :
    mapLv f (mapLv g L) = mapLv (fun k => f (g k)) L := by
  simp [mapLv, Option.map_map, Function.comp_def]

end Levels

/-! ### Renaming segments -/

theorem getD_map {α : Type u} {β : Type v} (F : α → β) (L : List α) (j : Nat) (d : α) :
    (L.map F).getD j (F d) = F (L.getD j d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]

/-- A segment renamed by `F` passes as the segment does, when the tests commute with `F` on
    a set `Q` that holds the segment and its ends. -/
theorem segCheck_map {τ : Type v} (F : τ → τ) (Q : τ → Prop) {nextB eqB obsEqB : τ → τ → Bool}
    (hn : ∀ a b, Q a → Q b → nextB (F a) (F b) = nextB a b)
    (he : ∀ a b, Q a → Q b → eqB (F a) (F b) = eqB a b)
    (ho : ∀ a b, Q a → Q b → obsEqB (F a) (F b) = obsEqB a b) {a c : τ} {L : List τ}
    (ha : Q a) (hc : Q c) (hL : ∀ x ∈ L, Q x) :
    segCheck nextB eqB obsEqB (F a) (F c) (L.map F) = segCheck nextB eqB obsEqB a c L := by
  have hg : ∀ j, Q (L.getD j a) := fun j => by
    by_cases h : j < L.length
    · rw [getD_eq_get _ h]; exact hL _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]; exact ha
  simp (disch := first | exact hg _ | exact ha | exact hc) only [segCheck, List.length_map,
    getD_map, hn, he, ho]

/-! ### Quotient certificates -/

/-- What a model checker emits under a symmetry: an `LCert` over orbit representatives,
    plus `ig k`, the renaming that maps node `ini k` to the `k`-th initial state, and
    `pi n j`, the renaming that maps the `j`-th successor of node `n` to the state of node
    `tgt n j`. The segment of edge `(n, j)` ends at `π⁻¹ • rep (tgt n j)`, the image of the
    actual successor; `q`, `wit` and `lv` are per representative and instance. -/
structure QCert (σ : Type u) (τ : Type v) (ι : Type x) (κ : Type y) (G : Type z)
    extends LCert σ τ ι κ where
  ig : Nat → G
  pi : Nat → Nat → G

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]

/-- Renamings of states, abstract states, fairness instances and helpers. No laws: the
    unfolded certificate (`Ren.expand`) is defined from these alone, so checking it in full
    (`Ren.ucheck`) needs nothing else. `o` only fixes the types. -/
structure Ren (o : LiveOracle σ τ O ι κ) (Γ : Grp.{z}) where
  S : Γ.G → σ → σ
  A : Γ.G → τ → τ
  I : Γ.G → ι → ι
  K : Γ.G → κ → κ

/-- The oracle is equivariant: the renamings are group actions, every test commutes with
    renaming, and the successors of a renamed state are renamings of the successors.
    Fairness instances (`I`) and helpers (`K`) are renamed too, so `WF` for every process
    stays one family. These hypotheses quantify over all states; for Spock's values they
    hold on a domain only: `LiveSymOn`, of which this is the case of the whole type
    (`LiveSym.toOn`). -/
structure LiveSym (o : LiveOracle σ τ O ι κ) (Γ : Grp.{z}) extends Ren o Γ where
  hS : GLaws Γ S
  hA : GLaws Γ A
  hI : GLaws Γ I
  hK : GLaws Γ K
  Ob : Γ.G → O → O
  hOb : GLaws Γ Ob
  succ_mem : ∀ g s s', s' ∈ o.succ (S g s) → S (Γ.inv g) s' ∈ o.succ s
  nextB : ∀ g a b, o.nextB (A g a) (A g b) = o.nextB a b
  obs_c : ∀ g s, o.obs_c (S g s) = Ob g (o.obs_c s)
  obs_a : ∀ g a, o.obs_a (A g a) = Ob g (o.obs_a a)
  AB : ∀ g i a b, o.AB (I g i) (A g a) (A g b) = o.AB i a b
  enB : ∀ g i a, o.enB (I g i) (A g a) = o.enB i a
  HB : ∀ g k s s', o.HB (K g k) (S g s) (S g s') = o.HB k s s'
  HenB : ∀ g k s, o.HenB (K g k) (S g s) = o.HenB k s
  sf : ∀ g k, o.sf (K g k) = o.sf k

/-- `LiveSym` relative to a domain. The renamings of states are a group action on `Wc` (for
    Spock: the well-formed values), and the oracle is equivariant on `Pc` and `Pa` (for
    Spock: well-formed states on which the evaluator under a symmetry answers). `Pc` and `Pa`
    are closed under the renamings, the successors of a `Pc` state are in `Wc`, and the
    observations of renamed states are compared without a renaming of observations. The
    renamings of instances and helpers are group actions outright: these are finite index
    sets, so a checker decides the laws. -/
structure LiveSymOn (o : LiveOracle σ τ O ι κ) (Γ : Grp.{z}) extends Ren o Γ where
  Wc : σ → Prop
  Pc : σ → Prop
  Pa : τ → Prop
  hI : GLaws Γ I
  hK : GLaws Γ K
  Pc_W : ∀ s, Pc s → Wc s
  Pc_S : ∀ g s, Pc s → Pc (S g s)
  Pa_A : ∀ g a, Pa a → Pa (A g a)
  S_mul : ∀ g h s, Wc s → S (Γ.mul g h) s = S g (S h s)
  S_inv_l : ∀ g s, Wc s → S (Γ.inv g) (S g s) = s
  S_inv_r : ∀ g s, Wc s → S g (S (Γ.inv g) s) = s
  A_mul : ∀ g h a, Pa a → A (Γ.mul g h) a = A g (A h a)
  A_inj : ∀ g a b, Pa a → Pa b → A g a = A g b → a = b
  succ_W : ∀ s s', Pc s → s' ∈ o.succ s → Wc s'
  succ_mem : ∀ g s s', Pc s → s' ∈ o.succ (S g s) → S (Γ.inv g) s' ∈ o.succ s
  nextB : ∀ g a b, Pa a → Pa b → o.nextB (A g a) (A g b) = o.nextB a b
  obs : ∀ g s a, Pc s → Pa a → o.obs_c s = o.obs_a a → o.obs_c (S g s) = o.obs_a (A g a)
  obs_a : ∀ g a b, Pa a → Pa b → (o.obs_a (A g a) = o.obs_a (A g b) ↔ o.obs_a a = o.obs_a b)
  AB : ∀ g i a b, Pa a → Pa b → o.AB (I g i) (A g a) (A g b) = o.AB i a b
  enB : ∀ g i a, Pa a → o.enB (I g i) (A g a) = o.enB i a
  HB : ∀ g k s s', Pc s → Wc s' → o.HB (K g k) (S g s) (S g s') = o.HB k s s'
  HenB : ∀ g k s, Pc s → o.HenB (K g k) (S g s) = o.HenB k s
  sf : ∀ g k, o.sf (K g k) = o.sf k

namespace Ren
variable {o : LiveOracle σ τ O ι κ} {Γ : Grp.{z}} (sy : Ren o Γ)
  (c : QCert σ τ ι κ Γ.G)

/-- The abstract end of edge `(n, j)`: the target's representative renamed back. -/
def qend (n j : Nat) : τ := sy.A (Γ.inv (c.pi n j)) (c.rep (c.tgt n j))

/-- `segFair` with the target's `q` read for the renamed instance `π • i`. -/
def segFairQ (i : ι) (n j : Nat) : Bool :=
  (List.range (c.m n j)).all fun l =>
    !o.enB i (c.g n j l) || c.q i n || c.q (sy.I (c.pi n j) i) (c.tgt n j) ||
      (List.range (c.m n j)).any fun l' => decide (l < l') && o.AB i (c.g n j l') (c.g n j (l' + 1))

def checkEdgeQ (n j : Nat) (s' : σ) : Bool :=
  decide (c.tgt n j < c.size) && decide (c.st (c.tgt n j) = sy.S (c.pi n j) s') &&
  segCheck o.nextB (fun a b => decide (a = b)) (fun a b => decide (o.obs_a a = o.obs_a b))
    (c.rep n) (sy.qend c n j) (c.seg n j) &&
  o.idx.all (fun i => !c.strong i || sy.segFairQ c i n j)

def checkNodeQ (n : Nat) : Bool :=
  decide (o.obs_c (c.st n) = o.obs_a (c.rep n)) &&
  o.idx.all (fun i => !o.enB i (c.rep n) || c.q i n) &&
  allIdx (sy.checkEdgeQ c n) (o.succ (c.st n)) 0

def checkInitQ (k : Nat) (s : σ) : Bool :=
  decide (c.ini k < c.size) && decide (sy.S (c.ig k) (c.st (c.ini k)) = s) &&
  o.initB (sy.A (c.ig k) (c.rep (c.ini k)))

/-- `strong` is constant on orbits of instances. -/
def strongInv : Bool :=
  Γ.elems.all fun g => o.idx.all fun i => c.strong (sy.I g i) == c.strong i

def nodeOKQ (i : ι) (n : Nat) : Bool :=
  !(c.strong i || c.q i n) ||
    (decide ((c.lv i n).length ≤ c.depth) &&
     lvOKl o.sf (fun k => o.HenB k (c.st n)) (c.q i n) (c.lv i n) &&
     edgeLex (fun k => o.HB k (c.st n) (c.st n)) (c.lv i n) (c.lv i n))

/-- The annotated edge rule: instance `i` at `n` against instance `π • i` at the target,
    whose levels are renamed back by `π⁻¹`. -/
def edgeOKQ (i : ι) (n j : Nat) (s' : σ) : Bool :=
  o.flag c.toLCert i n j ||
    (!c.strong i && !(c.q i n && c.q (sy.I (c.pi n j) i) (c.tgt n j))) ||
    edgeLex (fun k => o.HB k (c.st n) s') (c.lv i n)
      (mapLv (sy.K (Γ.inv (c.pi n j))) (c.lv (sy.I (c.pi n j) i) (c.tgt n j)))

def graphQ (i : ι) : Bool :=
  (List.range c.size).all fun n =>
    nodeOKQ (o := o) c i n && allIdx (sy.edgeOKQ c i n) (o.succ (c.st n)) 0

def qcheck : Bool :=
  allIdx (sy.checkInitQ c) o.inits 0 && (List.range c.size).all (sy.checkNodeQ c) &&
  sy.strongInv c && o.idx.all (sy.graphQ c)

/-! ### The orbit unfolding -/

/-- Number of renamings, node encoding `(n, g) ↦ n * len + index g`, and decoding. -/
def len : Nat := Γ.elems.length
def enc (n : Nat) (g : Γ.G) : Nat := n * len (Γ := Γ) + Γ.elems.idxOf g
def dn (N : Nat) : Nat := N / len (Γ := Γ)
def dg (N : Nat) : Γ.G := Γ.elems.getD (N % len (Γ := Γ)) Γ.one

/-- The successor index in the representative's list for edge `j` of the unfolded node. -/
def j0 (N j : Nat) : Nat :=
  let n := dn (Γ := Γ) N
  let g := dg (Γ := Γ) N
  let s := sy.S g (c.st n)
  (o.succ (c.st n)).idxOf (sy.S (Γ.inv g) ((o.succ s).getD j s))

/-- The full certificate the quotient certificate stands for. Node `N = (n, g)` has state
    `g • st n`; edge `j` is the representative's edge `j0`, renamed by `g`, and leads to
    `(tgt n j0, g π⁻¹)`; instance `I` at `N` is instance `g⁻¹ • I` at `n`. -/
def expand : LCert σ τ ι κ where
  size := c.size * len (Γ := Γ)
  st := fun N => sy.S (dg N) (c.st (dn (Γ := Γ) N))
  rep := fun N => sy.A (dg N) (c.rep (dn (Γ := Γ) N))
  ini := fun k => enc (c.ini k) (c.ig k)
  tgt := fun N j =>
    let k := sy.j0 c N j
    let n := dn (Γ := Γ) N
    enc (c.tgt n k) (Γ.mul (dg N) (Γ.inv (c.pi n k)))
  seg := fun N j => (c.seg (dn (Γ := Γ) N) (sy.j0 c N j)).map (sy.A (dg N))
  wit := fun I N j => c.wit (sy.I (Γ.inv (dg N)) I) (dn (Γ := Γ) N) (sy.j0 c N j)
  q := fun I N => c.q (sy.I (Γ.inv (dg N)) I) (dn (Γ := Γ) N)
  strong := c.strong
  depth := c.depth
  lv := fun I N => mapLv (sy.K (dg N)) (c.lv (sy.I (Γ.inv (dg N)) I) (dn (Γ := Γ) N))

/-! ### Decoding the unfolding -/

theorem len_pos (g : Γ.G) : 0 < len (Γ := Γ) :=
  List.length_pos_of_mem (Γ.mem g)

theorem idx_lt (g : Γ.G) : Γ.elems.idxOf g < len (Γ := Γ) :=
  List.idxOf_lt_length_of_mem (Γ.mem g)

theorem dn_enc (n : Nat) (g : Γ.G) : dn (Γ := Γ) (enc n g) = n := by
  have := idx_lt g
  show (n * len (Γ := Γ) + Γ.elems.idxOf g) / len (Γ := Γ) = n
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)

theorem dg_enc (n : Nat) (g : Γ.G) : dg (Γ := Γ) (enc n g) = g := by
  simp only [dg, enc, Nat.mul_add_mod_of_lt (idx_lt g)]
  rw [getD_eq_get _ (idx_lt g)]
  exact List.getElem_idxOf (idx_lt g)

theorem enc_lt {n size : Nat} (hn : n < size) (g : Γ.G) : enc n g < size * len (Γ := Γ) := by
  have h1 : (n + 1) * len (Γ := Γ) ≤ size * len (Γ := Γ) := Nat.mul_le_mul_right _ hn
  have := idx_lt g
  rw [Nat.succ_mul] at h1
  simp only [enc]; omega

theorem dn_lt {N size : Nat} (h : N < size * len (Γ := Γ)) : dn (Γ := Γ) N < size := by
  have hl : 0 < len (Γ := Γ) := by
    cases hL : len (Γ := Γ) with
    | zero => rw [hL, Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  exact (Nat.div_lt_iff_lt_mul hl).mpr h

/-! ### The quotient check, taken apart -/

/-- **Checked mode.** The unfolded certificate passes the full check. It is computed node by
    node from the quotient (memory stays the quotient's; time is the unreduced graph's), and
    is sound with no hypothesis on the renamings: `refines_unfolded`. -/
def ucheck : Bool := o.check (sy.expand c)

theorem refines_unfolded (h : sy.ucheck c = true) (e : exec σ)
    (he : o.concrete.toSpec.safety_stutter e) (hfair : ∀ k, fairness (o.sf k) (o.H k) e) :
    ∃ ea, o.abstract.toSpec.safety_stutter ea ∧
      (∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k))) ∧
      ∀ i, weak_fairness (o.A i) ea ∧ (c.strong i = true → strong_fairness (o.A i) ea) :=
  o.refines (sy.expand c) h e he hfair

theorem refines_spec_unfolded (h : sy.ucheck c = true)
    (hH : ∀ k, (o.sf k = false → o.H k ∈ o.concrete.fair ∨ o.H k ∈ o.concrete.sfair) ∧
      (o.sf k = true → o.H k ∈ o.concrete.sfair))
    (hA : ∀ a, a ∈ o.abstract.fair → ∃ i, o.A i = a)
    (hAs : ∀ a, a ∈ o.abstract.sfair → ∃ i, o.A i = a ∧ c.strong i = true)
    (e : exec σ) (he : o.concrete.behaviors e) :
    ∃ ea, o.abstract.behaviors ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) :=
  o.refines_spec (sy.expand c) h hH hA hAs e he

end Ren

namespace LiveSymOn
open Ren
variable {o : LiveOracle σ τ O ι κ} {Γ : Grp.{z}} {sy : LiveSymOn o Γ}
  {c : QCert σ τ ι κ Γ.G}

/-- The certificate lies in the domain of the symmetry: its states are in `Pc`, its
    representatives and the states of its segments in `Pa`. -/
structure On (sy : LiveSymOn o Γ) (c : QCert σ τ ι κ Γ.G) : Prop where
  st : ∀ n, n < c.size → sy.Pc (c.st n)
  rep : ∀ n, n < c.size → sy.Pa (c.rep n)
  seg : ∀ n j, n < c.size → ∀ a ∈ c.seg n j, sy.Pa a

theorem On.g (hc : sy.On c) {n : Nat} (hn : n < c.size) (j l : Nat) : sy.Pa (c.g n j l) := by
  unfold LCert.g
  by_cases h : l < (c.seg n j).length
  · rw [getD_eq_get _ h]; exact hc.seg n j hn _ (List.getElem_mem h)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    exact hc.rep n hn

theorem qcheck_init (h : sy.qcheck c = true) : allIdx (sy.checkInitQ c) o.inits 0 = true := by
  simp only [qcheck, Bool.and_eq_true] at h; exact h.1.1.1

theorem qcheck_node (h : sy.qcheck c = true) {n : Nat} (hn : n < c.size) :
    sy.checkNodeQ c n = true := by
  simp only [qcheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1.1.2 n hn

theorem qcheck_strong (h : sy.qcheck c = true) (g : Γ.G) (i : ι) :
    c.strong (sy.I g i) = c.strong i := by
  simp only [qcheck, strongInv, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1.2 g (Γ.mem g) i (o.idx_complete i)

theorem qcheck_graph (h : sy.qcheck c = true) (i : ι) : sy.graphQ c i = true := by
  simp only [qcheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 i (o.idx_complete i)

theorem qnode_edge (h : sy.checkNodeQ c n = true) {k : Nat} (hk : k < (o.succ (c.st n)).length) :
    sy.checkEdgeQ c n k (o.succ (c.st n))[k] = true := by
  simp only [checkNodeQ, Bool.and_eq_true] at h
  simpa using allIdx_get h.2 k hk

/-! ### Edges of the unfolding -/

/-- The states of the unfolding are in `Pc`. -/
theorem On.expand_st (hc : sy.On c) {N : Nat} (hN : N < (sy.expand c).size) :
    sy.Pc ((sy.expand c).st N) := sy.Pc_S _ _ (hc.st _ (dn_lt hN))

theorem j0_eq {N j : Nat} (hj : j < (o.succ ((sy.expand c).st N)).length) :
    sy.j0 c N j = (o.succ (c.st (dn (Γ := Γ) N))).idxOf
      (sy.S (Γ.inv (dg (Γ := Γ) N)) (o.succ ((sy.expand c).st N))[j]) := by
  simp only [j0]
  simp only [expand] at hj ⊢
  rw [getD_eq_get _ hj]

/-- The successor behind edge `j` of node `N`, renamed back, is a successor of the
    representative. -/
theorem back_mem (hc : sy.On c) {N j : Nat} (hN : N < (sy.expand c).size)
    (hj : j < (o.succ ((sy.expand c).st N)).length) :
    sy.S (Γ.inv (dg (Γ := Γ) N)) (o.succ ((sy.expand c).st N))[j] ∈
      o.succ (c.st (dn (Γ := Γ) N)) :=
  sy.succ_mem (dg N) _ _ (hc.st _ (dn_lt hN)) (List.getElem_mem hj)

/-- Edge `j` of node `N` is the representative's edge `j0`, renamed by `dg N`. -/
theorem j0_lt (hc : sy.On c) {N j : Nat} (hN : N < (sy.expand c).size)
    (hj : j < (o.succ ((sy.expand c).st N)).length) :
    sy.j0 c N j < (o.succ (c.st (dn (Γ := Γ) N))).length := by
  rw [j0_eq hj]
  exact List.idxOf_lt_length_of_mem (back_mem hc hN hj)

theorem j0_get (hc : sy.On c) {N j : Nat} (hN : N < (sy.expand c).size)
    (hj : j < (o.succ ((sy.expand c).st N)).length) :
    (o.succ (c.st (dn (Γ := Γ) N)))[sy.j0 c N j]'(j0_lt hc hN hj) =
      sy.S (Γ.inv (dg (Γ := Γ) N)) (o.succ ((sy.expand c).st N))[j] := by
  simp only [j0_eq hj]
  exact List.getElem_idxOf _

theorem expand_tgt_dn (N j : Nat) :
    dn (Γ := Γ) ((sy.expand c).tgt N j) = c.tgt (dn (Γ := Γ) N) (sy.j0 c N j) := dn_enc _ _

theorem expand_tgt_dg (N j : Nat) :
    dg (Γ := Γ) ((sy.expand c).tgt N j) =
      Γ.mul (dg (Γ := Γ) N) (Γ.inv (c.pi (dn (Γ := Γ) N) (sy.j0 c N j))) := dg_enc _ _

/-- Instance `I` at node `N` is instance `dg N⁻¹ • I` at the representative. -/
abbrev ii (sy : LiveSymOn o Γ) (N : Nat) (I : ι) : ι := sy.I (Γ.inv (dg (Γ := Γ) N)) I

theorem expand_m (N j : Nat) :
    (sy.expand c).m N j = c.m (dn (Γ := Γ) N) (sy.j0 c N j) := by
  simp [LCert.m, expand]

theorem expand_g (N j l : Nat) :
    (sy.expand c).g N j l = sy.A (dg (Γ := Γ) N) (c.g (dn (Γ := Γ) N) (sy.j0 c N j) l) := by
  simp only [LCert.g, expand]
  exact getD_map _ _ _ _

theorem expand_q_tgt (N j : Nat) (I : ι) :
    (sy.expand c).q I ((sy.expand c).tgt N j) =
      c.q (sy.I (c.pi (dn (Γ := Γ) N) (sy.j0 c N j)) (sy.ii N I))
        (c.tgt (dn (Γ := Γ) N) (sy.j0 c N j)) := by
  show c.q (sy.I (Γ.inv (dg ((sy.expand c).tgt N j))) I) (dn ((sy.expand c).tgt N j)) = _
  rw [expand_tgt_dn, expand_tgt_dg, sy.hI.inv_mul_inv]

theorem enB_ii (N : Nat) (I : ι) {a : τ} (ha : sy.Pa a) :
    o.enB I (sy.A (dg (Γ := Γ) N) a) = o.enB (sy.ii N I) a := by
  conv => lhs; rw [← sy.hI.inv_r (dg N) I]
  exact sy.enB _ _ _ ha

theorem AB_ii (N : Nat) (I : ι) {a b : τ} (ha : sy.Pa a) (hb : sy.Pa b) :
    o.AB I (sy.A (dg (Γ := Γ) N) a) (sy.A (dg (Γ := Γ) N) b) = o.AB (sy.ii N I) a b := by
  conv => lhs; rw [← sy.hI.inv_r (dg N) I]
  exact sy.AB _ _ _ _ ha hb

theorem expand_flag (hc : sy.On c) {N : Nat} (hN : N < (sy.expand c).size) (j : Nat) (I : ι) :
    o.flag (sy.expand c) I N j = o.flag c.toLCert (sy.ii N I) (dn (Γ := Γ) N) (sy.j0 c N j) := by
  simp only [LiveOracle.flag, expand_m, expand_g]
  rw [AB_ii N I (hc.g (dn_lt hN) _ _) (hc.g (dn_lt hN) _ _)]
  rfl

theorem expand_segFair (hc : sy.On c) {N : Nat} (hN : N < (sy.expand c).size) (j : Nat)
    (I : ι) :
    o.segFair (sy.expand c) I N j = sy.segFairQ c (sy.ii N I) (dn (Γ := Γ) N) (sy.j0 c N j) := by
  have hg := fun j l => hc.g (dn_lt hN) j l
  simp (disch := exact hg _ _) only [LiveOracle.segFair, segFairQ, expand_m, expand_g, enB_ii,
    AB_ii, expand_q_tgt]
  rfl

theorem lv_tgt (N j : Nat) (I : ι) :
    (sy.expand c).lv I ((sy.expand c).tgt N j) =
      mapLv (sy.K (dg (Γ := Γ) N))
        (mapLv (sy.K (Γ.inv (c.pi (dn (Γ := Γ) N) (sy.j0 c N j))))
          (c.lv (sy.I (c.pi (dn (Γ := Γ) N) (sy.j0 c N j)) (sy.ii N I))
            (c.tgt (dn (Γ := Γ) N) (sy.j0 c N j)))) := by
  show mapLv (sy.K (dg ((sy.expand c).tgt N j)))
    (c.lv (sy.I (Γ.inv (dg ((sy.expand c).tgt N j))) I) (dn ((sy.expand c).tgt N j))) = _
  rw [expand_tgt_dn, expand_tgt_dg, sy.hI.inv_mul_inv, mapLv_comp]
  congr 1
  funext k
  exact sy.hK.mul _ _ _

/-! ### The unfolding passes the full check -/

theorem allIdx_imp {α : Type u} {p p' : Nat → α → Bool} (hp : ∀ k a, p k a = true → p' k a = true) :
    ∀ {L : List α} {k : Nat}, allIdx p L k = true → allIdx p' L k = true
  | [], _, _ => rfl
  | a :: L, k, h => by
    simp only [allIdx, Bool.and_eq_true] at h ⊢
    exact ⟨hp _ _ h.1, allIdx_imp hp h.2⟩

theorem allIdx_of_get {α : Type u} {p : Nat → α → Bool} :
    ∀ {L : List α} {k : Nat}, (∀ j (h : j < L.length), p (k + j) L[j] = true) → allIdx p L k = true
  | [], _, _ => rfl
  | a :: L, k, h => by
    simp only [allIdx, Bool.and_eq_true]
    refine ⟨by have := h 0 (by simp); rwa [Nat.add_zero, List.getElem_cons_zero] at this,
      allIdx_of_get fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem strong_ii (h : sy.qcheck c = true) (N : Nat) (I : ι) :
    c.strong (sy.ii N I) = c.strong I := qcheck_strong h _ _

/-- The representative's edge behind edge `j` of node `N`. -/
theorem qedge (hc : sy.On c) (h : sy.qcheck c = true) {N j : Nat} (hN : N < (sy.expand c).size)
    (hj : j < (o.succ ((sy.expand c).st N)).length) :
    sy.checkEdgeQ c (dn (Γ := Γ) N) (sy.j0 c N j)
      (sy.S (Γ.inv (dg (Γ := Γ) N)) (o.succ ((sy.expand c).st N))[j]) = true := by
  have := qnode_edge (qcheck_node h (dn_lt hN)) (j0_lt hc hN hj)
  rwa [j0_get hc hN hj] at this

theorem expand_st_tgt (hc : sy.On c) (h : sy.qcheck c = true) {N j : Nat}
    (hN : N < (sy.expand c).size) (hj : j < (o.succ ((sy.expand c).st N)).length) :
    (sy.expand c).st ((sy.expand c).tgt N j) = (o.succ ((sy.expand c).st N))[j] := by
  have he := qedge hc h hN hj
  simp only [checkEdgeQ, Bool.and_eq_true, decide_eq_true_eq] at he
  have hst := he.1.1.2
  have hx : sy.Wc (o.succ ((sy.expand c).st N))[j] :=
    sy.succ_W _ _ (hc.expand_st hN) (List.getElem_mem hj)
  have hy := sy.succ_W _ _ (hc.st _ (dn_lt hN)) (back_mem hc hN hj)
  have hw := sy.Pc_W _ (hc.st _ he.1.1.1)
  show sy.S (dg ((sy.expand c).tgt N j)) (c.st (dn ((sy.expand c).tgt N j))) = _
  rw [expand_tgt_dn, expand_tgt_dg, sy.S_mul _ _ _ hw, hst, sy.S_inv_l _ _ hy,
    sy.S_inv_r _ _ hx]

theorem expand_edge (hc : sy.On c) (h : sy.qcheck c = true) {N j : Nat}
    (hN : N < (sy.expand c).size) (hj : j < (o.succ ((sy.expand c).st N)).length) :
    o.checkEdge (sy.expand c) N j (o.succ ((sy.expand c).st N))[j] = true := by
  have he := qedge hc h hN hj
  simp only [checkEdgeQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨hlt, -⟩, hseg⟩, hfair⟩ := he
  simp only [LiveOracle.checkEdge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, expand_st_tgt hc h hN hj⟩, ?_⟩, fun I hI => ?_⟩
  · show enc _ _ < _
    exact enc_lt hlt _
  · have hr : (sy.expand c).rep ((sy.expand c).tgt N j) =
        sy.A (dg (Γ := Γ) N) (sy.qend c (dn (Γ := Γ) N) (sy.j0 c N j)) := by
      show sy.A (dg ((sy.expand c).tgt N j)) (c.rep (dn ((sy.expand c).tgt N j))) = _
      rw [expand_tgt_dn, expand_tgt_dg, sy.A_mul _ _ _ (hc.rep _ hlt)]
      rfl
    rw [hr]
    show segCheck _ _ _ (sy.A (dg N) _) _ ((c.seg _ _).map (sy.A (dg N))) = true
    have hq : sy.Pa (sy.qend c (dn (Γ := Γ) N) (sy.j0 c N j)) := sy.Pa_A _ _ (hc.rep _ hlt)
    rw [segCheck_map (sy.A (dg N)) sy.Pa (eqB := fun a b => decide (a = b))
      (obsEqB := fun a b => decide (o.obs_a a = o.obs_a b)) (sy.nextB _)
      (fun a b ha hb => by
        simp only [decide_eq_decide]
        exact ⟨sy.A_inj _ _ _ ha hb, fun e => e ▸ rfl⟩)
      (fun a b ha hb => by simp only [decide_eq_decide]; exact sy.obs_a _ _ _ ha hb)
      (hc.rep _ (dn_lt hN)) hq (hc.seg _ _ (dn_lt hN))]
    exact hseg
  · rw [expand_segFair hc hN]
    have := hfair (sy.ii N I) (o.idx_complete _)
    show !c.strong I || _ = true
    rwa [strong_ii h] at this

theorem expand_node (hc : sy.On c) (h : sy.qcheck c = true) {N : Nat}
    (hN : N < (sy.expand c).size) : o.checkNode (sy.expand c) N = true := by
  have hq := qcheck_node h (dn_lt hN)
  simp only [checkNodeQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
  simp only [LiveOracle.checkNode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨?_, fun I _ => ?_⟩,
    allIdx_of_get fun j hj => by simpa using expand_edge hc h hN hj⟩
  · show o.obs_c (sy.S (dg N) _) = o.obs_a (sy.A (dg N) _)
    exact sy.obs _ _ _ (hc.st _ (dn_lt hN)) (hc.rep _ (dn_lt hN)) hq.1.1
  · show (!o.enB I (sy.A (dg N) _) || c.q (sy.ii N I) _) = true
    rw [enB_ii N I (hc.rep _ (dn_lt hN))]
    exact hq.1.2 _ (o.idx_complete _)

theorem expand_init (h : sy.qcheck c = true) :
    allIdx (o.checkInit (sy.expand c)) o.inits 0 = true := by
  refine allIdx_imp (fun k s hk => ?_) (qcheck_init h)
  simp only [checkInitQ, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [LiveOracle.checkInit, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨⟨hlt, hs⟩, hi⟩ := hk
  refine ⟨⟨enc_lt hlt _, ?_⟩, ?_⟩
  · show sy.S (dg (enc _ _)) (c.st (dn (enc _ _))) = s
    rw [dn_enc, dg_enc, hs]
  · show o.initB (sy.A (dg (enc _ _)) (c.rep (dn (enc _ _)))) = true
    rw [dn_enc, dg_enc]; exact hi

theorem expand_graph (hc : sy.On c) (h : sy.qcheck c = true) (I : ι) :
    (o.graph (sy.expand c) I).check o.sf ((sy.expand c).strong I) ((sy.expand c).lv I)
      (sy.expand c).depth = true := by
  simp only [LGraph.check, List.all_eq_true, List.mem_range, Bool.and_eq_true]
  intro N hN
  have hg := qcheck_graph h (sy.ii N I)
  simp only [graphQ, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hg
  obtain ⟨hnode, hedges⟩ := hg _ (dn_lt hN)
  have hinj : ∀ a b, sy.K (dg (Γ := Γ) N) a = sy.K (dg (Γ := Γ) N) b → a = b :=
    fun _ _ => sy.hK.inj
  have hP := hc.st _ (dn_lt hN)
  have hW := sy.Pc_W _ hP
  refine ⟨?_, fun j hj => ?_⟩
  · -- Node rule.
    simp only [LGraph.nodeOK]
    have hs : (sy.expand c).strong I = c.strong (sy.ii N I) := (strong_ii h N I).symm
    rw [hs]
    show (!(c.strong (sy.ii N I) || c.q (sy.ii N I) (dn N)) ||
      (decide ((mapLv _ (c.lv (sy.ii N I) (dn N))).length ≤ c.depth) &&
       lvOKl o.sf (fun k => o.HenB k (sy.S (dg N) (c.st (dn N)))) (c.q (sy.ii N I) (dn N))
        (mapLv _ (c.lv (sy.ii N I) (dn N))) &&
       edgeLex (fun k => o.HB k (sy.S (dg N) (c.st (dn N))) (sy.S (dg N) (c.st (dn N))))
        (mapLv _ (c.lv (sy.ii N I) (dn N))) (mapLv _ (c.lv (sy.ii N I) (dn N))))) = true
    rw [lvOKl_map, edgeLex_map hinj]
    simp (disch := first | exact hP | exact hW) only [sy.sf, sy.HenB, sy.HB]
    simpa [mapLv, nodeOKQ] using hnode
  · -- Edge rule.
    have hj' : j < (o.succ ((sy.expand c).st N)).length := hj
    have he := allIdx_get hedges _ (j0_lt hc hN hj')
    rw [Nat.zero_add, j0_get hc hN hj'] at he
    simp only [LGraph.edgeOK]
    show (o.flag (sy.expand c) I N j ||
      (!(sy.expand c).strong I && !((sy.expand c).q I N &&
        (sy.expand c).q I ((sy.expand c).tgt N j))) ||
      edgeLex (fun k => o.HB k ((sy.expand c).st N) ((sy.expand c).st ((sy.expand c).tgt N j)))
        ((sy.expand c).lv I N) ((sy.expand c).lv I ((sy.expand c).tgt N j))) = true
    have hs : (sy.expand c).strong I = c.strong (sy.ii N I) := (strong_ii h N I).symm
    rw [expand_flag hc hN, expand_q_tgt, lv_tgt, expand_st_tgt hc h hN hj', hs]
    show (o.flag c.toLCert (sy.ii N I) (dn N) (sy.j0 c N j) ||
      (!c.strong (sy.ii N I) && !(c.q (sy.ii N I) (dn N) &&
        c.q (sy.I (c.pi (dn N) (sy.j0 c N j)) (sy.ii N I)) (c.tgt (dn N) (sy.j0 c N j)))) ||
      edgeLex (fun k => o.HB k (sy.S (dg N) (c.st (dn N)))
          (o.succ ((sy.expand c).st N))[j])
        (mapLv (sy.K (dg N)) (c.lv (sy.ii N I) (dn N))) _) = true
    rw [edgeLex_map hinj]
    have hx : sy.Wc (o.succ ((sy.expand c).st N))[j] :=
      sy.succ_W _ _ (hc.expand_st hN) (List.getElem_mem hj')
    have hy := sy.succ_W _ _ hP (back_mem hc hN hj')
    have hu : (o.succ ((sy.expand c).st N))[j] =
        sy.S (dg N) (sy.S (Γ.inv (dg N)) (o.succ ((sy.expand c).st N))[j]) :=
      (sy.S_inv_r _ _ hx).symm
    rw [hu]
    simp (disch := first | exact hP | exact hy) only [sy.HB]
    simpa [edgeOKQ] using he

/-- **The orbit unfolding passes.** If the quotient check passes, the certificate lies in the
    domain of the symmetry and the oracle is equivariant there, the full certificate the
    quotient stands for passes `LiveOracle.check`: `qcheck` implies `ucheck`. -/
theorem expand_check (hc : sy.On c) (h : sy.qcheck c = true) :
    o.check (sy.expand c) = true := by
  simp only [LiveOracle.check, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨expand_init h, fun N hN => expand_node hc h hN⟩, fun I _ => expand_graph hc h I⟩

/-- **Soundness of quotient certificates**, relative to a domain. As `LiveOracle.refines`,
    for the model whose graph was reduced by the symmetry. -/
theorem refines (hc : sy.On c) (h : sy.qcheck c = true) (e : exec σ)
    (he : o.concrete.toSpec.safety_stutter e) (hfair : ∀ k, fairness (o.sf k) (o.H k) e) :
    ∃ ea, o.abstract.toSpec.safety_stutter ea ∧
      (∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k))) ∧
      ∀ i, weak_fairness (o.A i) ea ∧ (c.strong i = true → strong_fairness (o.A i) ea) :=
  o.refines (sy.expand c) (expand_check hc h) e he hfair

/-- **Refinement of fair specs from a quotient certificate**, relative to a domain. -/
theorem refines_spec (hc : sy.On c) (h : sy.qcheck c = true)
    (hH : ∀ k, (o.sf k = false → o.H k ∈ o.concrete.fair ∨ o.H k ∈ o.concrete.sfair) ∧
      (o.sf k = true → o.H k ∈ o.concrete.sfair))
    (hA : ∀ a, a ∈ o.abstract.fair → ∃ i, o.A i = a)
    (hAs : ∀ a, a ∈ o.abstract.sfair → ∃ i, o.A i = a ∧ c.strong i = true)
    (e : exec σ) (he : o.concrete.behaviors e) :
    ∃ ea, o.abstract.behaviors ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) :=
  o.refines_spec (sy.expand c) (expand_check hc h) hH hA hAs e he

end LiveSymOn

namespace LiveSym
open Ren
variable {o : LiveOracle σ τ O ι κ} {Γ : Grp.{z}} {sy : LiveSym o Γ}
  {c : QCert σ τ ι κ Γ.G}

/-- Equivariance on all states is equivariance on a domain: the whole type. -/
def toOn (sy : LiveSym o Γ) : LiveSymOn o Γ where
  toRen := sy.toRen
  Wc := fun _ => True
  Pc := fun _ => True
  Pa := fun _ => True
  hI := sy.hI
  hK := sy.hK
  Pc_W := fun _ _ => trivial
  Pc_S := fun _ _ _ => trivial
  Pa_A := fun _ _ _ => trivial
  S_mul := fun g h s _ => sy.hS.mul g h s
  S_inv_l := fun g s _ => sy.hS.inv_l g s
  S_inv_r := fun g s _ => sy.hS.inv_r g s
  A_mul := fun g h a _ => sy.hA.mul g h a
  A_inj := fun _ _ _ _ _ e => sy.hA.inj e
  succ_W := fun _ _ _ _ => trivial
  succ_mem := fun g s s' _ => sy.succ_mem g s s'
  nextB := fun g a b _ _ => sy.nextB g a b
  obs := fun g s a _ _ e => by rw [sy.obs_c, sy.obs_a, e]
  obs_a := fun g a b _ _ => by rw [sy.obs_a, sy.obs_a, sy.hOb.act_eq_iff]
  AB := fun g i a b _ _ => sy.AB g i a b
  enB := fun g i a _ => sy.enB g i a
  HB := fun g k s s' _ _ => sy.HB g k s s'
  HenB := fun g k s _ => sy.HenB g k s
  sf := sy.sf

theorem toOn_on (sy : LiveSym o Γ) (c : QCert σ τ ι κ Γ.G) : sy.toOn.On c :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- **The orbit unfolding passes.** If the quotient check passes and the oracle is
    equivariant, the full certificate the quotient stands for passes `LiveOracle.check`. -/
theorem expand_check (h : sy.qcheck c = true) : o.check (sy.expand c) = true :=
  LiveSymOn.expand_check (sy.toOn_on c) h

/-- **Soundness of quotient certificates.** As `LiveOracle.refines`, for the model whose
    graph was reduced by the symmetry. For Spock's values the hypotheses hold on a domain
    only: `LiveSymOn`, instantiated in `Cert/SpockSymFair.lean`. -/
theorem refines (h : sy.qcheck c = true) (e : exec σ)
    (he : o.concrete.toSpec.safety_stutter e) (hfair : ∀ k, fairness (o.sf k) (o.H k) e) :
    ∃ ea, o.abstract.toSpec.safety_stutter ea ∧
      (∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k))) ∧
      ∀ i, weak_fairness (o.A i) ea ∧ (c.strong i = true → strong_fairness (o.A i) ea) :=
  o.refines (sy.expand c) (expand_check h) e he hfair

/-- **Refinement of fair specs from a quotient certificate.** -/
theorem refines_spec (h : sy.qcheck c = true)
    (hH : ∀ k, (o.sf k = false → o.H k ∈ o.concrete.fair ∨ o.H k ∈ o.concrete.sfair) ∧
      (o.sf k = true → o.H k ∈ o.concrete.sfair))
    (hA : ∀ a, a ∈ o.abstract.fair → ∃ i, o.A i = a)
    (hAs : ∀ a, a ∈ o.abstract.sfair → ∃ i, o.A i = a ∧ c.strong i = true)
    (e : exec σ) (he : o.concrete.behaviors e) :
    ∃ ea, o.abstract.behaviors ea ∧
      ∃ f, StutterExpands f (fun n => o.obs_a (ea n)) (fun k => o.obs_c (e k)) :=
  o.refines_spec (sy.expand c) (expand_check h) hH hA hAs e he

end LiveSym

/-! ### Example: a token ring whose one quotient edge swaps the processes

Two processes pass a token (`s` is the holder). Under the swap both states are one orbit, so
the quotient has one node and a self-loop labelled by the swap. Each process gets the token
infinitely often (`WF(get p)` for both `p`). At the node (holder `false`), instance `true` is
enabled and its edge is the `get true` step; instance `false` is disabled. The unfolded node
(holder `true`) reads instance `false` as instance `true` of the representative, which is how
the one ranking covers both processes. -/

/-- `Bool` under `xor`, acting by `xor`. -/
def swap2 : Grp where
  G := Bool
  one := false
  mul := xor
  inv := id
  elems := [false, true]
  mem := fun g => by cases g <;> simp

theorem xorLaws : GLaws swap2 (xor : Bool → Bool → Bool) where
  mul := fun g h a => by cases g <;> cases h <;> cases a <;> rfl
  inv_l := fun g a => by cases g <;> cases a <;> rfl
  inv_r := fun g a => by cases g <;> cases a <;> rfl

theorem unitLaws : GLaws swap2 (fun (_ : Bool) (u : Unit) => u) where
  mul := fun _ _ _ => rfl
  inv_l := fun _ _ => rfl
  inv_r := fun _ _ => rfl

/-- Process `i` gets the token. -/
def getTok (i : Bool) : action Bool := fun a b => b = i ∧ a ≠ i

def ringNext : action Bool := fun s s' => s' = !s

def ringC : FairSpec Bool where
  init := fun s => s = false
  next := ringNext
  fair := [ringNext]

def ringA : FairSpec Bool where
  init := fun s => s = false
  next := ringNext
  fair := [getTok false, getTok true]

def ringLive : LiveOracle Bool Bool Bool Bool Unit where
  concrete := ringC
  abstract := ringA
  obs_c := id
  obs_a := id
  A := getTok
  inits := [false]
  inits_complete := fun s h => by simp [ringC] at h; simp [h]
  succ := fun s => [!s]
  succ_complete := fun s s' h => by simp [ringC, ringNext] at h; simp [h]
  initB := fun a => a == false
  initB_sound := fun a h => by simpa [ringA] using h
  nextB := fun a b => b == !a
  nextB_sound := fun a b h => by simpa [ringA, ringNext] using h
  idx := [false, true]
  idx_complete := fun i => by cases i <;> simp
  AB := fun i a b => b == i && a != i
  AB_sound := fun i a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2⟩
  enB := fun i a => a != i
  enB_complete := fun i a h => by obtain ⟨b, -, h⟩ := h; simpa using h
  H := fun _ => ringNext
  sf := fun _ => false
  HB := fun _ s s' => s' == !s
  HB_complete := fun _ s s' h => by simp only [ringNext] at h; simp [h]
  HenB := fun _ _ => true
  HenB_sound := fun _ s _ => ⟨!s, rfl⟩

def ringSym : LiveSym ringLive swap2 where
  S := xor
  A := xor
  I := xor
  K := fun _ u => u
  hS := xorLaws
  hA := xorLaws
  hI := xorLaws
  hK := unitLaws
  Ob := xor
  hOb := xorLaws
  succ_mem := fun g s s' h => by
    simp only [ringLive, List.mem_singleton] at h ⊢
    subst h; cases g <;> cases s <;> rfl
  nextB := fun g a b => by cases g <;> cases a <;> cases b <;> rfl
  obs_c := fun _ _ => rfl
  obs_a := fun _ _ => rfl
  AB := fun g i a b => by cases g <;> cases i <;> cases a <;> cases b <;> rfl
  enB := fun g i a => by cases g <;> cases i <;> cases a <;> rfl
  HB := fun g k s s' => by cases g <;> cases s <;> cases s' <;> rfl
  HenB := fun _ _ _ => rfl
  sf := fun _ _ => rfl

/-- One node (holder `false`), one edge to itself through the swap. -/
def ringQ : QCert Bool Bool Bool Unit Bool where
  size := 1
  st := fun _ => false
  rep := fun _ => false
  ini := fun _ => 0
  tgt := fun _ _ => 0
  seg := fun _ _ => [false, true]
  wit := fun _ _ _ => 0
  q := fun i _ => i
  strong := fun _ => false
  depth := 1
  lv := fun i _ => if i then [(0, some ())] else []
  ig := fun _ => false
  pi := fun _ _ => true

theorem ringQ_check : ringSym.qcheck ringQ = true := by decide

theorem ring_live (e : exec Bool) (he : ringC.behaviors e) :
    ∃ ea, ringA.behaviors ea ∧ ∃ f, StutterExpands f (fun n => ea n) (fun k => e k) :=
  ringSym.refines_spec ringQ_check
    (fun _ => ⟨fun _ => Or.inl (by simp [ringLive, ringC]), fun h => by cases h⟩)
    (fun a ha => by
      simp [ringLive, ringA] at ha
      rcases ha with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩)
    (fun a ha => by simp [ringLive, ringA] at ha) e he

/-- Negative checks: an edge labelled with the wrong renaming fails the state check, and
    dropping the ranking of the enabled instance fails the node rule. -/
def ringQwrong : QCert Bool Bool Bool Unit Bool := { ringQ with pi := fun _ _ => false }
def ringQnorank : QCert Bool Bool Bool Unit Bool := { ringQ with lv := fun _ _ => [] }

theorem ringQwrong_fails : ringSym.qcheck ringQwrong = false := by decide
theorem ringQnorank_fails : ringSym.qcheck ringQnorank = false := by decide



theorem ringQ_ucheck : ringSym.ucheck ringQ = true := by decide

/-! ### The naive rule is unsound

The naive quotient rule reads every instance as itself along an edge: the same checks as
`qcheck` without renaming instances or helper levels. Model `nl`: the holder never changes
and a bit flips; abstractly each process must get the token (`WF(acq p)`), which the only
behavior violates for process `true`. Its two representatives are joined by swap edges. The
naive rule accepts the certificate, `qcheck` and `ucheck` reject it. (Counterexample from
the Fable review of this file.) -/

namespace Ren
variable {σ τ O ι κ : Type} [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]
variable {o : LiveOracle σ τ O ι κ} {Γ : Grp.{0}} (sy : Ren o Γ) (c : QCert σ τ ι κ Γ.G)

def segFairN (i : ι) (n j : Nat) : Bool :=
  (List.range (c.m n j)).all fun l =>
    !o.enB i (c.g n j l) || c.q i n || c.q i (c.tgt n j) ||
      (List.range (c.m n j)).any fun l' => decide (l < l') && o.AB i (c.g n j l') (c.g n j (l' + 1))
def checkEdgeN (n j : Nat) (s' : σ) : Bool :=
  decide (c.tgt n j < c.size) && decide (c.st (c.tgt n j) = sy.S (c.pi n j) s') &&
  segCheck o.nextB (fun a b => decide (a = b)) (fun a b => decide (o.obs_a a = o.obs_a b))
    (c.rep n) (sy.qend c n j) (c.seg n j) &&
  o.idx.all (fun i => !c.strong i || segFairN (o := o) c i n j)
def checkNodeN (n : Nat) : Bool :=
  decide (o.obs_c (c.st n) = o.obs_a (c.rep n)) &&
  o.idx.all (fun i => !o.enB i (c.rep n) || c.q i n) &&
  allIdx (sy.checkEdgeN c n) (o.succ (c.st n)) 0
def edgeOKN (i : ι) (n j : Nat) (s' : σ) : Bool :=
  o.flag c.toLCert i n j ||
    (!c.strong i && !(c.q i n && c.q i (c.tgt n j))) ||
    edgeLex (fun k => o.HB k (c.st n) s') (c.lv i n) (c.lv i (c.tgt n j))
def graphN (i : ι) : Bool :=
  (List.range c.size).all fun n =>
    nodeOKQ (o := o) c i n && allIdx (edgeOKN (o := o) c i n) (o.succ (c.st n)) 0
/-- The naive quotient rule (unsound). -/
def ncheck : Bool :=
  allIdx (sy.checkInitQ c) o.inits 0 && (List.range c.size).all (sy.checkNodeN c) &&
  sy.strongInv c && o.idx.all (graphN (o := o) c)
end Ren

def acq (i : Bool) : action (Bool × Bool) := fun a b => b.1 = i ∧ a.1 ≠ i
def flipX : action (Bool × Bool) := fun s s' => s' = (s.1, !s.2)
def nlC : FairSpec (Bool × Bool) where
  init := fun s => s = (false, false)
  next := flipX
  fair := [flipX]
def nlA : FairSpec (Bool × Bool) where
  init := fun s => s = (false, false)
  next := flipX
  fair := [acq false, acq true]

def nlLive : LiveOracle (Bool × Bool) (Bool × Bool) (Bool × Bool) Bool Unit where
  concrete := nlC
  abstract := nlA
  obs_c := id
  obs_a := id
  A := acq
  inits := [(false, false)]
  inits_complete := fun s h => by simp [nlC] at h; simp [h]
  succ := fun s => [(s.1, !s.2)]
  succ_complete := fun s s' h => by simp [nlC, flipX] at h; simp [h]
  initB := fun a => a == (false, false)
  initB_sound := fun a h => by simpa [nlA] using h
  nextB := fun a b => b == (a.1, !a.2)
  nextB_sound := fun a b h => by simpa [nlA, flipX] using h
  idx := [false, true]
  idx_complete := fun i => by cases i <;> simp
  AB := fun i a b => b.1 == i && a.1 != i
  AB_sound := fun i a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2⟩
  enB := fun i a => a.1 != i
  enB_complete := fun i a h => by obtain ⟨b, -, h⟩ := h; simpa using h
  H := fun _ => flipX
  sf := fun _ => false
  HB := fun _ s s' => s' == (s.1, !s.2)
  HB_complete := fun _ s s' h => by simp only [flipX] at h; simp [h]
  HenB := fun _ _ => true
  HenB_sound := fun _ s _ => ⟨(s.1, !s.2), rfl⟩

def nlRen : Ren nlLive swap2 where
  S := fun g s => (xor g s.1, xor g s.2)
  A := fun g s => (xor g s.1, xor g s.2)
  I := xor
  K := fun _ u => u

/-- Representatives `(false, false)` and `(true, false)`; both edges through the swap. -/
def nlQ : QCert (Bool × Bool) (Bool × Bool) Bool Unit Bool where
  size := 2
  st := fun n => (n == 1, false)
  rep := fun n => (n == 1, false)
  ini := fun _ => 0
  tgt := fun n _ => 1 - n
  seg := fun n _ => [(n == 1, false), (n == 1, true)]
  wit := fun _ _ _ => 0
  q := fun i n => (n == 1) != i
  strong := fun _ => false
  depth := 1
  lv := fun _ _ => [(0, some ())]
  ig := fun _ => false
  pi := fun _ _ => true

theorem nl_naive_accepts : nlRen.ncheck nlQ = true := by decide
theorem nl_qcheck_rejects : nlRen.qcheck nlQ = false := by decide
theorem nl_ucheck_rejects : nlRen.ucheck nlQ = false := by decide

/-! ### A three-process ring: non-involutive renamings, renamed helpers

`Z/3` acting by addition on holders, instances and helpers (`pass k`: holder `k` passes).
One node; the edge's renaming is `2` (`= -1`). The ranking puts instance `1` (next to get
the token) at rank 0 and instance `2` at rank 1, both with helper `pass 0`. With the wrong
renaming or a flat ranking the check fails; the naive rule rejects this live model too
(incomplete as well as unsound). -/

def z3 : Grp where
  G := Fin 3
  one := 0
  mul := (· + ·)
  inv := fun g => -g
  elems := [0, 1, 2]
  mem := fun g => by revert g; decide

theorem addLaws : GLaws z3 (fun (g a : Fin 3) => g + a) where
  mul := fun (g h a : Fin 3) => by revert g h a; decide
  inv_l := fun (g a : Fin 3) => by revert g a; decide
  inv_r := fun (g a : Fin 3) => by revert g a; decide

def get3 (i : Fin 3) : action (Fin 3) := fun a b => b = i ∧ a ≠ i
def pass3 (k : Fin 3) : action (Fin 3) := fun s s' => s = k ∧ s' = s + 1
def r3C : FairSpec (Fin 3) where
  init := fun s => s = 0
  next := fun s s' => s' = s + 1
  fair := [pass3 0, pass3 1, pass3 2]
def r3A : FairSpec (Fin 3) where
  init := fun s => s = 0
  next := fun s s' => s' = s + 1
  fair := [get3 0, get3 1, get3 2]

def r3Live : LiveOracle (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3) where
  concrete := r3C
  abstract := r3A
  obs_c := id
  obs_a := id
  A := get3
  inits := [0]
  inits_complete := fun s h => by simp [r3C] at h; simp [h]
  succ := fun s => [s + 1]
  succ_complete := fun s s' h => by simp [r3C] at h; simp [h]
  initB := fun a => a == 0
  initB_sound := fun a h => by simpa [r3A] using h
  nextB := fun a b => b == a + 1
  nextB_sound := fun a b h => by simpa [r3A] using h
  idx := [0, 1, 2]
  idx_complete := by decide
  AB := fun i a b => b == i && a != i
  AB_sound := fun i a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2⟩
  enB := fun i a => a != i
  enB_complete := fun i a h => by obtain ⟨b, -, h⟩ := h; simpa using h
  H := pass3
  sf := fun _ => false
  HB := fun k s s' => s == k && s' == s + 1
  HB_complete := fun k s s' h => by obtain ⟨rfl, rfl⟩ := h; simp
  HenB := fun k s => s == k
  HenB_sound := fun k s h => ⟨s + 1, by simpa using h, rfl⟩

def r3Sym : LiveSym r3Live z3 where
  S := fun (g : Fin 3) a => g + a
  A := fun (g : Fin 3) a => g + a
  I := fun (g : Fin 3) a => g + a
  K := fun (g : Fin 3) a => g + a
  hS := addLaws
  hA := addLaws
  hI := addLaws
  hK := addLaws
  Ob := fun (g : Fin 3) a => g + a
  hOb := addLaws
  succ_mem := fun (g s s' : Fin 3) => by revert g s s'; simp only [r3Live]; decide
  nextB := fun (g a b : Fin 3) => by revert g a b; simp only [r3Live]; decide
  obs_c := fun _ _ => rfl
  obs_a := fun _ _ => rfl
  AB := fun (g i a b : Fin 3) => by revert g i a b; simp only [r3Live]; decide
  enB := fun (g i a : Fin 3) => by revert g i a; simp only [r3Live]; decide
  HB := fun (g k s s' : Fin 3) => by revert g k s s'; simp only [r3Live]; decide
  HenB := fun (g k s : Fin 3) => by revert g k s; simp only [r3Live]; decide
  sf := fun _ _ => rfl

def r3Q (p : Fin 3) : QCert (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3) where
  size := 1
  st := fun _ => 0
  rep := fun _ => 0
  ini := fun _ => 0
  tgt := fun _ _ => 0
  seg := fun _ _ => [0, 1]
  wit := fun _ _ _ => 0
  q := fun i _ => i != 0
  strong := fun _ => false
  depth := 1
  lv := fun i _ => if i = 1 then [(0, some 0)] else if i = 2 then [(1, some 0)] else []
  ig := fun _ => 0
  pi := fun _ _ => p

theorem r3_qcheck : r3Sym.qcheck (r3Q 2) = true := by decide
theorem r3_ucheck : r3Sym.ucheck (r3Q 2) = true := by decide
theorem r3_wrong_pi : r3Sym.qcheck (r3Q 1) = false := by decide
theorem r3_naive_rejects : r3Sym.ncheck (r3Q 2) = false := by decide
def r3Qflat : QCert (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3) :=
  { r3Q 2 with lv := fun i _ => if i = 0 then [] else [(0, some 0)] }
theorem r3_flat : r3Sym.qcheck r3Qflat = false := by decide

/-- Strong instances: the same ring with every instance marked strong (node rule at every
    node, `segFairQ` on the edge). -/
def r3Qs : QCert (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3) :=
  { r3Q 2 with strong := fun _ => true,
               lv := fun i _ => if i = 1 then [(0, some 0)] else if i = 2 then [(1, some 0)]
                 else [(2, none)] }
theorem r3s_qcheck : r3Sym.qcheck r3Qs = true := by decide
theorem r3s_ucheck : r3Sym.ucheck r3Qs = true := by decide

theorem r3_live (e : exec (Fin 3)) (he : r3C.behaviors e) :
    ∃ ea, r3A.behaviors ea ∧ ∃ f, StutterExpands f (fun n => ea n) (fun k => e k) :=
  r3Sym.refines_spec r3_qcheck
    (fun k => ⟨fun _ => Or.inl (by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
      rcases this with rfl | rfl | rfl <;> simp [r3Live, r3C]), fun h => by cases h⟩)
    (fun a ha => by
      simp [r3Live, r3A] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)
    (fun a ha => by simp [r3Live, r3A] at ha) e he

end LeslieSim
