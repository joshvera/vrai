import Pipeline.IR.CheckSym
import TypedTLA.Temporal

/-!
# The parts of a model on orbit representatives

`verifyIRSym` reads a lowered program's `init`, `next` and invariants. Liveness and refinement
read more of a model: a state predicate, a mapping, one fairness action. Each is lowered into
a context of its own, with the constants and the symmetry of the model:

* an action is the `next` of `lowerSym` on the model with that action (`Lowers.next`);
* an expression of the state is function 1 of `lowerVal`, read by `valueS` (`LowersVal`).

Contexts of one `SymModel` allow the same renamings (`Alike`, `Shape.alike`), so a state that
one of them represents is represented in all. `Orb c g s x` says the Typed TLA state `s` is the
representative `x` renamed by `g`; `Orb.succ`, `Orb.act` and `Orb.val` carry what the evaluator
under a symmetry answers at `x` to Typed TLA at `s`: the successors, renamed, and the value,
renamed. They are `SpockIR`'s equivariance and agreement theorems followed by `Lowers`.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx Renaming Env evalF evalS)
open SpockIR.Val (WF rename)

/-! ### Equality of IR values, decided -/

mutual
theorem eqB_refl : ∀ a : SpockIR.Val, SpockIR.Val.eqB a a = true
  | .bool _ | .int _ | .atom _ _ => by simp [SpockIR.Val.eqB]
  | .struct _ f | .ctor _ _ f | .tuple f | .set f | .seq f => by
    simp [SpockIR.Val.eqB, eqBL_refl f]
  | .map f => by simp [SpockIR.Val.eqB, eqBP_refl f]
theorem eqBL_refl : ∀ l : List SpockIR.Val, SpockIR.Val.eqBL l l = true
  | [] => by simp [SpockIR.Val.eqBL]
  | a :: as => by simp [SpockIR.Val.eqBL, eqB_refl a, eqBL_refl as]
theorem eqBP_refl : ∀ l : List (SpockIR.Val × SpockIR.Val), SpockIR.Val.eqBP l l = true
  | [] => by simp [SpockIR.Val.eqBP]
  | (a, b) :: as => by simp [SpockIR.Val.eqBP, eqB_refl a, eqB_refl b, eqBP_refl as]
end

/-- Equality of IR values. -/
def eqI (a b : SpockIR.Val) : Bool := SpockIR.Val.eqB a b

theorem eqI_iff {a b : SpockIR.Val} : eqI a b = true ↔ a = b :=
  ⟨SpockIR.Val.eqB_sound a b, fun h => h ▸ eqB_refl a⟩

theorem eqI_false {a b : SpockIR.Val} : eqI a b = false ↔ a ≠ b :=
  ⟨fun h e => by rw [eqI_iff.2 e] at h; exact Bool.noConfusion h, fun h => Bool.eq_false_iff.2 fun e => h (eqI_iff.1 e)⟩

/-! ### Renamings -/

theorem rename_inj {g : Renaming} {a b : SpockIR.Val} (ha : WF a) (hb : WF b)
    (h : a.rename g = b.rename g) : a = b := by
  rw [← SpockIR.Val.rename_inv g a ha, h, SpockIR.Val.rename_inv g b hb]

/-- Two contexts allow the same renamings: the same permuted types, constants and atom types. -/
structure Alike (c c' : Ctx) : Prop where
  sym : c.prog.model.symmetry = c'.prog.model.symmetry
  consts : c.consts = c'.consts
  types : c.prog.types = c'.prog.types

theorem Alike.ok {c c' : Ctx} (h : Alike c c') {g : Renaming} (hg : g.Ok c) : g.Ok c' := by
  refine ⟨?_, ?_, ?_⟩
  · have : c'.perm = c.perm := by funext t; simp [Ctx.perm, h.sym]
    rw [this]; exact hg.within
  · rw [← h.consts]; exact hg.consts
  · rw [← h.types]; exact hg.atoms

/-- A context lowered from `S` with frames of `N` locals: what a renaming is checked against. -/
structure Shape (S : SymModel) (N : Nat) (c : Ctx) : Prop where
  sym : c.prog.model.symmetry = S.sym.map (·.1)
  consts : ∀ ws, constVals N S.consts = some ws → c.consts = ws.toArray
  some : ∃ ws, constVals N S.consts = some ws
  types : c.prog.types = #[]

theorem Shape.alike {S S' : SymModel} {N : Nat} {c c' : Ctx} (h : Shape S N c)
    (h' : Shape S' N c') (hc : S.consts = S'.consts) (hs : S.sym = S'.sym) : Alike c c' := by
  obtain ⟨ws, hws⟩ := h.some
  exact ⟨by rw [h.sym, h'.sym, hs], by rw [h.consts ws hws, h'.consts ws (hc ▸ hws)],
    by rw [h.types, h'.types]⟩

theorem lowerSym_shape {S : SymModel} {N : Nat} {c : Ctx} (h : lowerSym S N = some c) :
    Shape S N c := by
  simp only [lowerSym, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ws, hws, as, -, i, -, nx, -, is, -, h⟩ := h
  split at h
  · cases h
    exact ⟨rfl, fun ws' h' => by rw [hws] at h'; cases h'; rfl, ⟨ws, hws⟩, rfl⟩
  · cases h

/-! ### An expression of the state -/

/-- **The lowering of one expression of the state**, under the constants of `S`: function 1 of
the program, which has no steps. -/
def lowerVal (S : SymModel) (N : Nat) (e : Expr) : Option Ctx := do
  let ws ← constVals N S.consts
  let x ← lowerE N [] [] (scopeOf S.consts selfScope) e
  if S.consts.length < N then
    pure ⟨program N (mk (.bool true)) .stop .stop (letsE 1 0 S.consts.length x) false
      (S.sym.map (·.1)), ws.toArray⟩
  else none

theorem lowerVal_shape {S : SymModel} {N : Nat} {e : Expr} {c : Ctx}
    (h : lowerVal S N e = some c) : Shape S N c := by
  simp only [lowerVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ws, hws, x, -, h⟩ := h
  split at h
  · cases h
    exact ⟨rfl, fun ws' h' => by rw [hws] at h'; cases h'; rfl, ⟨ws, hws⟩, rfl⟩
  · cases h

/-- The value of function 1 at the state `x`, by the plain evaluator. -/
def value (c : Ctx) (x : SpockIR.Val) : SpockIR.M SpockIR.Val :=
  match c.prog.fns[1]? with
  | some fn => SpockIR.eval c SpockIR.maxDepth ((Env.new fn.locals.length).put 0 x) fn.body
  | none => SpockIR.unsup "no function 1"

/-- The same under a symmetry. -/
def valueS (c : Ctx) (x : SpockIR.Val) : SpockIR.M SpockIR.Val :=
  match c.prog.fns[1]? with
  | some fn => evalS SpockIR.budget c SpockIR.maxDepth ((Env.new fn.locals.length).put 0 x) fn.body
  | none => SpockIR.unsup "no function 1"

/-- A value that the evaluator under a symmetry finds is well-formed, and the plain evaluator
finds its renaming at the renamed state. -/
theorem value_rename {c : Ctx} {g : Renaming} (hok : g.Ok c) {x u : SpockIR.Val} (hx : WF x)
    (h : valueS c x = .ok u) : WF u ∧ value c (x.rename g) = .ok (u.rename g) := by
  unfold valueS at h
  unfold value
  cases hf : c.prog.fns[1]? with
  | none => rw [hf] at h; cases h
  | some fn =>
    simp only [hf] at h ⊢
    have r := (SpockIR.eqAt hok SpockIR.budget).eval SpockIR.maxDepth _ _ fn.body
      ((SpockIR.RE.new (g := g) fn.locals.length).put (v := x) ⟨rfl, hx⟩ 0)
    rw [h] at r
    generalize hq : evalS SpockIR.budget c SpockIR.maxDepth
      ((Env.new fn.locals.length).put 0 (x.rename g)) fn.body = q at r
    cases q with
    | error e => exact False.elim r
    | ok u' =>
      obtain ⟨rfl, hu⟩ := r
      exact ⟨hu, SpockIR.evalS_ok hq⟩

/-- **Agreement**: a value under a symmetry is the plain evaluator's. -/
theorem valueS_ok {c : Ctx} {x u : SpockIR.Val} (h : valueS c x = .ok u) : value c x = .ok u := by
  unfold valueS at h
  unfold value
  cases hf : c.prog.fns[1]? with
  | none => rw [hf] at h; cases h
  | some fn =>
    simp only [hf] at h ⊢
    exact SpockIR.evalS_ok h

/-- **What a check needs of the context of an expression `φ` of the state**: a value of the
plain evaluator is the encoding of Typed TLA's, under the mode `cfg` (a model's `Model.cfg`). -/
structure LowersVal (cfg : Cfg) (φ : Expr) (c : Ctx) : Prop where
  val : ∀ {s w}, Canon s → value c (enc s) = .ok w →
    ∃ v, evalM cfg .empty (Model.env s) φ = .ok v ∧ Canon v ∧ enc v = w

theorem lowerVal_lowers {S : SymModel} {N : Nat} {e : Expr} {c : Ctx}
    (h : lowerVal S N e = some c) : LowersVal S.model.cfg (bindE S.consts e) c := by
  simp only [lowerVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ws, hws, x, hx, h⟩ := h
  split at h
  · next hN =>
    cases h
    have hC := fun P => constsAt_of (cfg := S.model.cfg) (P := P) (pre := []) hws
    simp only [List.nil_append, List.length_nil] at hC
    refine ⟨fun {s w} hs hv => ?_⟩
    generalize hc : Ctx.mk _ ws.toArray = c at hv
    have hv' : evalF SpockIR.budget c SpockIR.maxDepth ((Env.new N).put 0 (enc s))
        (letsE 1 0 S.consts.length x) = .ok w := by
      subst hc
      simpa [value, SpockIR.eval, program, frameLocals] using hv
    subst hc
    obtain ⟨ρ', env', hR', hE, -, hF, -⟩ :=
      binds S.consts 0 (envRel_self (by omega) hs) (show 1 + _ ≤ N by omega) (hC _)
    obtain ⟨m, hm⟩ := hF _ _ _ hv'
    rw [hE]
    exact sim_e e hx _ _ _ _ _ _ _ (Rel.ofEnv hR' tableIn_nil (Or.inl rfl)) hm
  · cases h

/-- `true`, answered. -/
def isTrueS : SpockIR.M SpockIR.Val → Bool
  | .ok (.bool true) => true
  | _ => false

/-- `false`, answered. -/
def isFalseS : SpockIR.M SpockIR.Val → Bool
  | .ok (.bool false) => true
  | _ => false

theorem isTrueS_iff {r : SpockIR.M SpockIR.Val} : isTrueS r = true ↔ r = .ok (.bool true) := by
  unfold isTrueS; split <;> simp_all

theorem isFalseS_iff {r : SpockIR.M SpockIR.Val} : isFalseS r = true ↔ r = .ok (.bool false) := by
  unfold isFalseS; split <;> simp_all

/-! ### A state and its representative -/

/-- The Typed TLA state `s` is the representative `x` renamed by `g`. -/
structure Orb (c : Ctx) (g : Renaming) (s : Val) (x : SpockIR.Val) : Prop where
  canon : Canon s
  wf : WF x
  ok : g.Ok c
  eq : enc s = x.rename g

theorem repSym_iff {c : Ctx} {s : Val} {x : SpockIR.Val} : RepSym c s x ↔ ∃ g, Orb c g s x :=
  ⟨fun ⟨h1, h2, g, h3, h4⟩ => ⟨g, h1, h2, h3, h4⟩, fun ⟨g, h1, h2, h3, h4⟩ => ⟨h1, h2, g, h3, h4⟩⟩

theorem Orb.to {c c' : Ctx} {g : Renaming} {s : Val} {x : SpockIR.Val} (o : Orb c g s x)
    (h : Alike c c') : Orb c' g s x := ⟨o.canon, o.wf, h.ok o.ok, o.eq⟩

/-- **What a check needs of the context of an action `a`**: the plain evaluator's successors
are Typed TLA's, under the mode `cfg` (a model's `Model.cfg`). A context that `Lowers` a model
is one for its `next` (`Lowers.act`). -/
def LowersAct (cfg : Cfg) (a : Action) (c : Ctx) : Prop :=
  ∀ {s l}, Canon s → c.successors (enc s) = .ok l →
    Listed (evalActionM cfg (Model.env s) a) l

theorem Lowers.act {M : Model} {c : Ctx} (h : Lowers M c) : LowersAct M.cfg M.next c :=
  fun hs hl => h.next hs hl

/-- **The steps at a represented state** are the renamed steps at its representative: for the
action that `c` lowers as `next`. -/
theorem Orb.succ {M : Model} {a : Action} {c : Ctx} {g : Renaming} {s : Val} {x : SpockIR.Val}
    {l : List SpockIR.Val} (hL : LowersAct M.cfg a c) (o : Orb c g s x) (hl : c.successorsS x = .ok l) :
    (∀ y ∈ l, WF y) ∧
    (∀ s', M.Act a s s' → Canon s' ∧ ∃ y ∈ l, enc s' = y.rename g) ∧
    (∀ y ∈ l, ∃ s', M.Act a s s' ∧ Canon s' ∧ enc s' = y.rename g) := by
  obtain ⟨-, hwl, l', hl', hp⟩ := SpockIR.successors_rename o.ok o.wf hl
  rw [← o.eq] at hl'
  obtain ⟨-, h2, h3⟩ := hL o.canon hl'
  refine ⟨hwl, fun s' hs' => ?_, fun y hy => ?_⟩
  · obtain ⟨hc', hm⟩ := h2 s' hs'
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (hp.mem_iff.1 hm)
    exact ⟨hc', y, hy, e.symm⟩
  · obtain ⟨s', hs', e⟩ := h3 _ (hp.mem_iff.2 (List.mem_map_of_mem hy))
    exact ⟨s', hs', (h2 s' hs').1, e⟩

/-- A step to the state that `y` represents is `y` among the successors. -/
theorem Orb.step_iff {M : Model} {a : Action} {c : Ctx} {g : Renaming} {s s' : Val} {x y : SpockIR.Val}
    {l : List SpockIR.Val} (hL : LowersAct M.cfg a c) (o : Orb c g s x) (hl : c.successorsS x = .ok l)
    (hs' : Canon s') (hy : WF y) (e : enc s' = y.rename g) : M.Act a s s' ↔ y ∈ l := by
  obtain ⟨hw, h1, h2⟩ := o.succ hL hl
  constructor
  · intro hn
    obtain ⟨-, y', hy', e'⟩ := h1 s' hn
    rw [rename_inj hy (hw y' hy') (e.symm.trans e')]; exact hy'
  · intro hm
    obtain ⟨s'', hn, hc, e'⟩ := h2 y hm
    rw [enc_inj hs' hc (e.trans e'.symm)]; exact hn

/-- **Enabled at a represented state** is a successor of the representative that is not it. -/
theorem Orb.enabled_iff {M : Model} {a : Action} {c : Ctx} {g : Renaming} {s : Val} {x : SpockIR.Val}
    {l : List SpockIR.Val} (hL : LowersAct M.cfg a c) (o : Orb c g s x) (hl : c.successorsS x = .ok l) :
    Enabled (M.Act a) s ↔ ∃ y ∈ l, y ≠ x := by
  obtain ⟨hw, h1, h2⟩ := o.succ hL hl
  constructor
  · rintro ⟨s', hn, hne⟩
    obtain ⟨hc, y, hy, e⟩ := h1 s' hn
    exact ⟨y, hy, fun h => hne (enc_inj hc o.canon (by rw [e, h, o.eq]))⟩
  · rintro ⟨y, hy, hne⟩
    obtain ⟨s', hn, -, e⟩ := h2 y hy
    exact ⟨s', hn, fun h => hne (rename_inj (hw y hy) o.wf (by rw [← e, h, o.eq]))⟩

/-- **The value at a represented state** is the renamed value at its representative. -/
theorem Orb.val {M : Model} {φ : Expr} {c : Ctx} {g : Renaming} {s : Val} {x u : SpockIR.Val}
    (hP : LowersVal M.cfg φ c) (o : Orb c g s x) (h : valueS c x = .ok u) :
    WF u ∧ ∃ v, M.ev (Model.env s) φ = .ok v ∧ Canon v ∧ enc v = u.rename g := by
  obtain ⟨hu, hv⟩ := value_rename o.ok o.wf h
  rw [← o.eq] at hv
  exact ⟨hu, hP.val o.canon hv⟩

/-- A Boolean that the evaluator under a symmetry answers at the representative is Typed
TLA's at the state. -/
theorem Orb.bool {M : Model} {φ : Expr} {c : Ctx} {g : Renaming} {s : Val} {x : SpockIR.Val} {b : Bool}
    (hP : LowersVal M.cfg φ c) (o : Orb c g s x) (h : valueS c x = .ok (.bool b)) :
    M.ev (Model.env s) φ = .ok (.bool b) := by
  obtain ⟨-, v, hv, hc, e⟩ := o.val hP h
  rw [hv, enc_bool hc (by simpa using e)]

/-! ### From a successor to its representative -/

/-- Some hint renames `y` into the tree, and `p` holds at every node of the tree that a hint
renames `y` to. So what `p` reads (a rank) is read at the orbit of `y`, whichever of its
members the tree holds. -/
def orbitAll (tbls : List Table) (t : ITree) (p : SpockIR.Val → Bool) (y : SpockIR.Val) : Bool :=
  inOrbit tbls t y &&
    tbls.all fun tbl => let y' := y.rename (.ofTable tbl); !inTree t y' || p y'

/-- A state that a renaming of `y` encodes is represented by each node that a hint renames `y`
to. -/
theorem orb_rep {c : Ctx} {tbls : List Table} {t : ITree} (hH : Hints c tbls) {g : Renaming}
    {s' : Val} {y : SpockIR.Val} {tbl : Table} (hy : WF y) (htbl : tbl ∈ tbls)
    (hin : inTree t (y.rename (.ofTable tbl)) = true) (hg : g.Ok c) (hs' : Canon s')
    (e : enc s' = y.rename g) :
    RepSym c s' (y.rename (.ofTable tbl)) ∧ y.rename (.ofTable tbl) ∈ t.toList := by
  have hk := hH.ok tbl htbl
  have hw := SpockIR.Val.wf_rename (.ofTable tbl) y hy
  refine ⟨⟨hs', hw, g.comp (Renaming.ofTable tbl).inv, hg.comp hk.inv, ?_⟩, inTree_sound hin⟩
  rw [← SpockIR.Val.rename_comp g _ _ hw, SpockIR.Val.rename_inv _ y hy, e]

theorem orbitAll_sound {c : Ctx} {tbls : List Table} {t : ITree} (hH : Hints c tbls)
    {p : SpockIR.Val → Bool} {g : Renaming} {s' : Val} {y : SpockIR.Val} (hy : WF y)
    (h : orbitAll tbls t p y = true) (hg : g.Ok c) (hs' : Canon s') (e : enc s' = y.rename g) :
    ∃ x', RepSym c s' x' ∧ x' ∈ t.toList ∧ p x' = true := by
  simp only [orbitAll, inOrbit, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨tbl, htbl, hin⟩, hall⟩ := h
  obtain ⟨hr, hm⟩ := orb_rep hH hy htbl hin hg hs' e
  refine ⟨_, hr, hm, ?_⟩
  rcases hall tbl htbl with h | h
  · rw [hin] at h; cases h
  · exact h

end Pipeline.IR
