import Pipeline.IR.Sym
import Pipeline.IR.Check
import SpockIR.Group

/-!
# `verifyIRSym`: the verdict on orbit representatives

`verifyIRSym S` lowers `S` (`lowerSym`), searches the lowered program's states under the
evaluator under a symmetry (`SpockIR.Ctx.successorsS`), keeping the least renaming of each
state, and checks closure up to renaming on the tree found: the initial states and the
successors of every node have a renaming in the tree, the invariants are `true` at every node.

A renaming is a table (`SpockIR.Renaming.ofTable`): per atom type, the images of its atoms.
The tables are untrusted hints. A table that is not a permutation renames nothing, by
construction. `tableOk` checks the rest of `Renaming.Ok`: the table lists permuted types only,
and its renaming fixes every constant. There is no certificate and nothing per model is proved.

`checkIRSym_sound` is the `Rep` instance with `X = SpockIR.Val` and
`R s x := Canon s ∧ WF x ∧ ∃ g, g.Ok c ∧ enc s = x.rename g`: a state is represented by every
representative of its orbit, so no canonical form is needed, and the search's choice of the
least renaming is not trusted. At a representative `x`,

1. the IR's equivariance (`SpockIR.successors_rename`, `predicate_rename`) carries the answer
   of the evaluator under a symmetry to the plain evaluator on `x.rename g`, which is `enc s`;
2. `Lowers` (`sim_e`, `sim_a`) carries that to Typed TLA at `s`.

So Typed TLA needs no exhaustive mode and no equivariance theorem of its own.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx Renaming TypeId)
open SpockIR.Val (WF rename)

/-- A renaming as a table: for each listed atom type, the images of its atoms `0..n-1`. -/
abbrev Table := List (TypeId × List Nat)

/-- **The check of a hint**: the table lists permuted types only and its renaming fixes every
constant. -/
def tableOk (c : Ctx) (tbl : Table) : Bool :=
  tbl.all (fun e => c.perm e.1) && c.constsFixed (.ofTable tbl)

/-- A checked table is a renaming the model allows, for a program without type declarations
(the lowering writes none, and `Renaming.Ok.atoms` then asks nothing). -/
theorem tableOk_sound {c : Ctx} {tbl : Table} (hT : c.prog.types = #[])
    (h : tableOk c tbl = true) : (Renaming.ofTable tbl).Ok c := by
  simp only [tableOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨.of_table h.1, c.constsFixed_sound h.2, fun d nm names e => by simp [hT] at e⟩

/-- Some table renames `w` into the tree. -/
def inOrbit (tbls : List Table) (t : ITree) (w : SpockIR.Val) : Bool :=
  tbls.any fun tbl => inTree t (w.rename (.ofTable tbl))

/-- What `checkIRSym` checks at one representative. -/
def checkAtSym (c : Ctx) (tbls : List Table) (t : ITree) (x : SpockIR.Val) : Bool :=
  match c.successorsS x with
  | .ok l =>
    l.all (inOrbit tbls t) &&
      c.prog.model.invariants.all (fun f => isOkTrue (c.predicateS f x)) &&
      (!c.prog.model.deadlock || !l.isEmpty)
  | .error _ => false

def checkGlobalSym (c : Ctx) (tbls : List Table) (t : ITree) : Bool :=
  c.prog.types.isEmpty && tableOk c [] && tbls.all (tableOk c) &&
    c.prog.model.assumptions.all (fun f => isOkTrue (closedPred c f)) &&
    match c.initStatesS with
    | .ok l => !l.isEmpty && l.all (inOrbit tbls t)
    | .error _ => false

/-- The closure check, up to the renamings `tbls`, on a tree of representatives. -/
def checkIRSym (c : Ctx) (tbls : List Table) (t : ITree) : Bool :=
  checkGlobalSym c tbls t && t.all (checkAtSym c tbls t)

section sound
variable {M : Model} {c : Ctx} {tbls : List Table} {t : ITree}

/-- A state is represented by `x` when its encoding is a renaming of `x`. -/
def RepSym (c : Ctx) (s : Val) (x : SpockIR.Val) : Prop :=
  Canon s ∧ WF x ∧ ∃ g : Renaming, g.Ok c ∧ enc s = x.rename g

/-- What the global check establishes about the hints. -/
structure Hints (c : Ctx) (tbls : List Table) : Prop where
  id : (Renaming.ofTable []).Ok c
  ok : ∀ tbl ∈ tbls, (Renaming.ofTable tbl).Ok c

/-- A well-formed value with a renaming in the tree is a renaming of a node. -/
theorem inOrbit_sound (hH : Hints c tbls) {w : SpockIR.Val} (hw : WF w)
    (h : inOrbit tbls t w = true) :
    ∃ x g, x ∈ t.toList ∧ WF x ∧ g.Ok c ∧ w = x.rename g := by
  simp only [inOrbit, List.any_eq_true] at h
  obtain ⟨tbl, htbl, hin⟩ := h
  exact ⟨_, _, inTree_sound hin, SpockIR.Val.wf_rename _ w hw, (hH.ok tbl htbl).inv,
    (SpockIR.Val.rename_inv _ w hw).symm⟩

theorem checkGlobalSym_sound (hL : Lowers M c) (h : checkGlobalSym c tbls t = true) :
    Hints c tbls ∧ M.Global ∧ ∀ s, M.Init s → ∃ x, RepSym c s x ∧ x ∈ t.toList := by
  simp only [checkGlobalSym, Bool.and_eq_true, List.all_eq_true, isOkTrue_iff,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hT, hid⟩, htb⟩, hA⟩, hI⟩ := h
  have hH : Hints c tbls := ⟨tableOk_sound hT hid, fun tbl h => tableOk_sound hT (htb tbl h)⟩
  refine ⟨hH, ?_⟩
  split at hI
  · next l hl =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hI
    obtain ⟨hne, hin⟩ := hI
    obtain ⟨hl', hwf, -⟩ := SpockIR.initStates_rename hH.id hl
    obtain ⟨h1, h2, h3⟩ := hL.init hl'
    refine ⟨⟨hL.assumes hA, h1, ?_⟩, fun s hs => ?_⟩
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨s, hs, -⟩ := h3 w hw
      exact ⟨s, hs⟩
    · obtain ⟨hc, hm⟩ := h2 s hs
      obtain ⟨x, g, hx, hwx, hg, e⟩ := inOrbit_sound hH (hwf _ hm) (hin _ hm)
      exact ⟨x, ⟨hc, hwx, g, hg, e⟩, hx⟩
  · cases hI

theorem checkAtSym_sound (hL : Lowers M c) (hH : Hints c tbls) {s : Val} {x : SpockIR.Val}
    (hx : RepSym c s x) (h : checkAtSym c tbls t x = true) :
    M.Local s ∧ ∀ s', M.Next s s' → ∃ x', RepSym c s' x' ∧ x' ∈ t.toList := by
  obtain ⟨hs, hwx, g, hg, he⟩ := hx
  unfold checkAtSym at h
  split at h
  · next l hl =>
    simp only [Bool.and_eq_true, List.all_eq_true, isOkTrue_iff, Bool.or_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hin, hinv⟩, hdead⟩ := h
    obtain ⟨-, hwl, l', hl', hp⟩ := SpockIR.successors_rename hg hwx hl
    rw [← he] at hl'
    obtain ⟨h1, h2, h3⟩ := hL.next hs hl'
    refine ⟨⟨h1, hL.invs hs fun f hf => ?_, fun hd => ?_⟩, fun s' hs' => ?_⟩
    · rw [he]; exact SpockIR.predicate_rename hg f hwx (hinv f hf)
    · rw [hL.deadlock] at hdead
      rcases hdead with h | h
      · rw [hd] at h; cases h
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h
        obtain ⟨s', hs', -⟩ := h3 _ (hp.mem_iff.2 (List.mem_map_of_mem hy))
        exact List.ne_nil_of_mem hs'
    · obtain ⟨hc', hm⟩ := h2 s' hs'
      obtain ⟨y, hy, e⟩ := List.mem_map.1 (hp.mem_iff.1 hm)
      obtain ⟨x', k, hx', hwx', hk, rfl⟩ := inOrbit_sound hH (hwl y hy) (hin y hy)
      refine ⟨x', ⟨hc', hwx', g.comp k, hg.comp hk, ?_⟩, hx'⟩
      rw [← e, SpockIR.Val.rename_comp g k x' hwx']
  · cases h

/-- The closure check on representatives as a `Rep` instance. -/
def checkIRSym.rep (hL : Lowers M c) (h : checkGlobalSym c tbls t = true) :
    Rep M SpockIR.Val where
  R := RepSym c
  T := (· ∈ t.toList)
  checks := fun x => checkAtSym c tbls t x = true
  global := (checkGlobalSym_sound hL h).2.1
  init := (checkGlobalSym_sound hL h).2.2
  local_ := fun _ _ hx _ hc => (checkAtSym_sound hL (checkGlobalSym_sound hL h).1 hx hc).1
  step := fun _ _ s' hx _ hc hn =>
    (checkAtSym_sound hL (checkGlobalSym_sound hL h).1 hx hc).2 s' hn

/-- **A tree of representatives closed up to checked renamings proves the model safe.** -/
theorem checkIRSym_sound (hL : Lowers M c) (h : checkIRSym c tbls t = true) : Safe M := by
  simp only [checkIRSym, Bool.and_eq_true] at h
  exact rep_sound (checkIRSym.rep hL h.1) (fun x hx => Tree.all_sound h.2 x hx)

end sound

/-! ### The search (untrusted) and the hints -/

/-- The least renaming of `w` by the tables, and a table that gives it (the empty table, the
identity, for `w` itself). -/
def leastWith (tbls : List Table) (w : SpockIR.Val) : SpockIR.Val × Table :=
  tbls.foldl (fun m tbl =>
    let w' := w.rename (.ofTable tbl)
    if cmpS w' m.1 == .lt then (w', tbl) else m) (w, [])

/-- The least renaming of `w` by the tables: the representative the search keeps. -/
def leastOf (tbls : List Table) (w : SpockIR.Val) : SpockIR.Val := (leastWith tbls w).1

/-- The representatives reachable within `fuel` levels, under the evaluator under a symmetry. -/
def searchSym (c : Ctx) (tbls : List Table) (fuel : Nat) : ITree :=
  Tree.search cmpS (fun x => ((c.successorsS x).toOption.getD []).map (leastOf tbls))
    ((c.initStatesS.toOption.getD []).map (leastOf tbls)) fuel

/-- Every way to insert `x` into `l`. -/
def insertions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

/-- The permutations of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertions x)

/-- The tables of the permutations of the first `n` atoms of block `b`. -/
def blockTables (b n : Nat) : List (List Nat) :=
  (perms ((List.range n).map (b * blockSize + ·))).map (List.range (b * blockSize) ++ ·)

/-- The tables of the whole group: one permutation per block. -/
def groupTables : List (TypeId × Nat) → List Table
  | [] => [[]]
  | (b, n) :: rest => (blockTables b n).flatMap fun p => (groupTables rest).map ((b, p) :: ·)

/-- **Lower, search on representatives and check**, in one closed term. `tbls` are the
renamings tried (by default the whole group of `S.sym`), `frame` the locals of a frame, and
`fuel` bounds the search's depth. -/
def verifyIRSym (S : SymModel) (tbls : List Table := groupTables S.sym) (frame : Nat := 32)
    (fuel : Nat := 1000) : Bool :=
  match lowerSym S frame with
  | some c => checkIRSym c tbls (searchSym c tbls fuel)
  | none => false

/-- **The verdict on representatives is a verdict about the Typed TLA model.** -/
theorem verifyIRSym_sound {S : SymModel} {tbls : List Table} {frame fuel : Nat}
    (h : verifyIRSym S tbls frame fuel = true) : Safe S.closed := by
  unfold verifyIRSym at h
  split at h
  · next c hc => exact checkIRSym_sound (lowerSym_lowers hc) h
  · cases h

/-- The number of representatives the search finds. -/
def repCount (S : SymModel) (tbls : List Table := groupTables S.sym) (frame : Nat := 32)
    (fuel : Nat := 1000) : Nat :=
  match lowerSym S frame with
  | some c => (searchSym c tbls fuel).toList.length
  | none => 0

end Pipeline.IR
