import SpockIR.LoopEquiv

/-!
# The evaluator under a symmetry commutes with a renaming

For a renaming `g` that the model's symmetry allows (`Renaming.Ok g c`), the evaluator under a
symmetry (`SpockIR.SymEval`) commutes with `Val.rename g`, errors included.

* `Renaming.Ok g c`: `g` moves atoms of the model's `symmetry` types only, maps the atoms of
  each atoms type onto themselves, and fixes the constants. `Renaming.Ok.of_check` reduces the
  last to a check for constants without permuted atoms (`Ctx.constsOk`);
  `Renaming.Ok.of_table` (`SpockIR.Group`) is the check for a renaming given by a table, with
  constants that may hold permuted atoms.
* `evalS_rename`: in an environment of well-formed values,
  `evalS n c fuel (env.map (rename g)) e = (evalS n c fuel env e).map (rename g)`.
  `evalS_wf`: the value is well-formed.
* `runActionS_rename`, `successorsS_rename`, `initStatesS_rename`: the successors on renamed
  arguments are the renamed successors in some order (`RC g false`), with the same error
  otherwise; `predicateS_rename`: a predicate answers the same on the renamed state.
* With agreement (`SpockIR.SymAgree`), for the plain evaluator: `successors_rename`,
  `successors_rename_mem`, `successors_rename_inv` (the relativized `LiveSym.succ_mem` of
  `Cert/Sym.lean`), `initStates_rename`, `predicate_rename`.

The proof is `eqAt`, by induction on the budget, over the relation `RelM`: one case per
expression kind from the operator lemmas (`SpockIR.OpsEquiv`) and the loop lemmas
(`SpockIR.LoopEquiv`). Actions go through their `Act` programs: `PRel` relates two programs
whose outcomes both fail or list the renamed successors in some order, and `stepD_rel` is by
recursion on the step. The error of a failed action is `symErr` on both sides, so errors
inside a step need only correspond.

Renaming is by structure (`Val.rename`, `SpockIR.Rename`) and the statement is an equation
between results, not a bisimulation: the engine and the certificate checker compare renamed
states for equality.

## Open goals

* `LiveSym` (`Cert/Sym.lean`) quantifies over all states and asks for group actions. Here the
  hypotheses are relative to well-formed states and to states on which `successorsS` answers.
  The relativized form is `LiveSymOn` (`Cert/Sym.lean`) and its instance from this file
  `QFile.symS` (`Cert/SpockSymFair.lean`): fair refinement from the representatives.
  `Ctx.Reps.reach` (`SpockIR.Group`) is the safety half: reachable states are renamings of
  representatives.
* A type domain whose values hold atoms of a permuted type (a variant with a process field)
  is refused: its order depends on the names, and that it is a permutation is not proved.
* `Cert/SpockSym.lean` (the checked mode) renames with its own `partial def Val.rename` over
  generator lists; it is not connected to `Val.rename` here. The fast mode
  (`Cert/SpockSymFair.lean`) renames with `Val.rename` here.
* Well-typed programs pass the dynamic checks: not proved (the checks stand in for a typing
  theorem of the IR).
-/

namespace SpockIR

open Val Composed

/-! ### Renamings of a model -/

/-- A renaming the model's symmetry allows: it moves atoms of the permuted types only, within
each type's atoms, and fixes the constants. -/
structure Renaming.Ok (g : Renaming) (c : Ctx) : Prop where
  within : g.Within c.perm
  consts : ∀ (k : Nat) (v : Val), c.consts[k]? = some v → WF v ∧ v.rename g = v
  atoms : ∀ d nm names, c.prog.types[d]? = some ⟨nm, .atoms names⟩ →
    ∀ i, g.f d i < names.length ↔ i < names.length

/-- The constants are well-formed and hold no atom of a permuted type: a check. -/
def Ctx.constsOk (c : Ctx) : Bool :=
  c.consts.all fun v => canon v && compat v v && !mentions c.perm v

theorem Renaming.Ok.of_check {g : Renaming} {c : Ctx} (hw : g.Within c.perm)
    (hc : c.constsOk = true)
    (ha : ∀ d nm names, c.prog.types[d]? = some ⟨nm, .atoms names⟩ →
      ∀ i, g.f d i < names.length ↔ i < names.length) : g.Ok c := by
  refine ⟨hw, fun k v e => ?_, ha⟩
  have := Array.all_eq_true'.1 hc v (Array.mem_of_getElem? e)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨⟨this.1.1, this.1.2⟩, rename_of_not_mentions hw v this.2 ⟨this.1.1, this.1.2⟩⟩

variable {g : Renaming}

/-! ### Type domains -/

theorem RD.fixed {P : TypeId → Bool} {xs : List Val} (h : ∀ x ∈ xs, WF x ∧ x.rename g = x) :
    RD g (Dom.of P xs) (Dom.of P xs) := by
  have e : xs.map (rename g) = xs := map_eq_self fun x hx => (h x hx).2
  exact ⟨rfl, List.Perm.of_eq e.symm, fun _ => e.symm, fun x hx => (h x hx).1⟩

theorem rangeVals_int {lo hi : Int} {xs : List Val} (h : rangeVals lo hi = .ok xs) :
    ∀ x ∈ xs, WF x ∧ x.rename g = x := by
  unfold rangeVals at h
  split at h
  · cases h; intro x hx; cases hx
  · split at h
    · cases h
    · cases h
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨wf_int _, rfl⟩

theorem RD.atoms {c : Ctx} (hok : g.Ok c) {d : TypeId} {nm : String} {names : List String}
    (e : c.prog.types[d]? = some ⟨nm, .atoms names⟩) :
    RD g (Dom.of c.perm ((List.range names.length).map (Val.atom d)))
      (Dom.of c.perm ((List.range names.length).map (Val.atom d))) := by
  have hf := hok.atoms d nm names e
  refine ⟨rfl, ?_, fun ho => ?_, fun x hx => ?_⟩
  · show ((List.range names.length).map (Val.atom d)).Perm
      (((List.range names.length).map (Val.atom d)).map (rename g))
    rw [List.map_map]
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun a => ?_
    · exact (List.pairwise_map.2 (List.nodup_range.imp fun h e => h (by cases e; rfl)))
    · refine (List.pairwise_map.2 (List.nodup_range.imp fun {a b} h e => h ?_))
      simp only [Function.comp, rename_atom, Val.atom.injEq, true_and] at e
      have := congrArg (g.fi d) e
      rwa [g.left, g.left] at this
    · simp only [List.mem_map, List.mem_range, Function.comp, rename_atom]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨g.fi d i, (hf _).1 (by rw [g.right]; exact hi), by rw [g.right]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨g.f d i, (hf _).2 hi, rfl⟩
  · show (List.range names.length).map (Val.atom d) =
      ((List.range names.length).map (Val.atom d)).map (rename g)
    refine (map_eq_self fun x hx => ?_).symm
    refine rename_of_not_mentions hok.within x ?_ ?_
    · cases hv : mentions c.perm x
      · rfl
      · have : ((List.range names.length).map (Val.atom d)).any (mentions c.perm) = true :=
          List.any_eq_true.2 ⟨x, hx, hv⟩
        simp [Dom.of, this] at ho
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact wf_atom _ _
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact wf_atom _ _

theorem fixedVals_ok {P : TypeId → Bool} (hg : g.Within P) {m : M (List Val)} {xs : List Val}
    (h : fixedVals P m = .ok xs) : ∀ x ∈ xs, WF x ∧ x.rename g = x := by
  unfold fixedVals at h
  cases m with
  | error e => cases h
  | ok ys =>
    replace h : (if _ then _ else _ : M (List Val)) = .ok xs := h
    split at h
    · rename_i hall
      cases h
      intro x hx
      have := List.all_eq_true.1 hall x hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨⟨this.1.1, this.1.2⟩, rename_of_not_mentions hg x this.2 ⟨this.1.1, this.1.2⟩⟩
    · cases h

theorem mapM_ok {α β : Type} {f : α → M β} : ∀ {l : List α} {ys : List β},
    l.mapM f = .ok ys → All₂ (fun a b => f a = .ok b) l ys
  | [], ys, h => by cases h; exact .nil
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h; cases h
        exact .cons ha (mapM_ok hl)

theorem All₂.exists_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {ys : List β},
    All₂ R l ys → ∀ y ∈ ys, ∃ a ∈ l, R a y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, r⟩ := h.exists_left y hy; exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

theorem mem_product : ∀ {doms : List (List Val)} {fs : List Val},
    fs ∈ product doms ↔ All₂ (· ∈ ·) fs doms
  | [], fs => by
    cases fs
    · simp [product]; exact .nil
    · simp [product]; intro h; cases h
  | d :: doms, fs => by
    cases fs with
    | nil => simp [product]; intro h; cases h
    | cons y fs =>
      simp only [product, List.mem_flatMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨x, hx, t, ht, rfl, rfl⟩; exact .cons hx (mem_product.1 ht)
      · intro h; cases h with
        | cons hy hr => exact ⟨y, hy, fs, mem_product.2 hr, rfl, rfl⟩

/-- The listed values of a type are closed under a renaming of the context. -/
theorem enumVals_closed {c : Ctx} (hok : g.Ok c) : ∀ {n : Nat} {t : TyId} {xs : List Val},
    enumVals c n t = .ok xs → ∀ x ∈ xs, x.rename g ∈ xs
  | 0, _, _, h => by cases h
  | n + 1, t, xs, h => by
    have fieldsClosed : ∀ {α : Type} (τ : α → TyId) {l : List α} {doms : List (List Val)},
        All₂ (fun a d => enumVals c n (τ a) = .ok d) l doms →
        ∀ fs ∈ product doms, (fs.map (rename g)) ∈ product doms := by
      intro α τ l doms hd fs hfs
      refine mem_product.2 ?_
      have hf := mem_product.1 hfs
      clear hfs
      induction hf generalizing l with
      | nil => exact .nil
      | cons hx _ ih =>
        cases hd with
        | cons ht hd => exact .cons (enumVals_closed hok ht _ hx) (ih hd)
    unfold enumVals at h
    split at h
    · cases h; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
    · rename_i lo hi _
      cases h1 : (c.consts[lo]?.getD default).asInt with
      | error _ => rw [h1] at h; cases h
      | ok a =>
        cases h2 : (c.consts[hi]?.getD default).asInt with
        | error _ => rw [h1, h2] at h; cases h
        | ok b =>
          rw [h1, h2] at h
          intro x hx
          rw [(rangeVals_int (g := g) h x hx).2]; exact hx
    · rename_i d _
      split at h
      · rename_i nm names e2
        cases h; intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact List.mem_map.2 ⟨g.f d i, List.mem_range.2 ((hok.atoms d nm names e2 i).2
          (List.mem_range.1 hi)), by simp⟩
      · rename_i nm ctors e2
        cases hp : (ctors.zipIdx.mapM fun ((cn : Ctor), (i : Nat)) => do
            let doms ← cn.fields.mapM (fun (f : Field) => enumVals c n f.ty)
            pure ((product doms).map (Val.ctor d i))) with
        | error _ => rw [hp] at h; cases h
        | ok parts =>
          rw [hp] at h; cases h
          intro x hx
          obtain ⟨part, hpart, hx⟩ := List.mem_flatten.1 hx
          obtain ⟨⟨cn, i⟩, -, hci⟩ := (mapM_ok hp).exists_left part hpart
          cases hd : cn.fields.mapM (fun (f : Field) => enumVals c n f.ty) with
          | error _ => simp only [hd] at hci; cases hci
          | ok doms =>
            simp only [hd] at hci; cases hci
            obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 hx
            refine List.mem_flatten.2 ⟨_, hpart, ?_⟩
            rw [rename_ctor]
            exact List.mem_map.2 ⟨_, fieldsClosed Field.ty (mapM_ok hd) fs hfs, rfl⟩
      · rename_i nm fields e2
        cases hd : fields.mapM (fun (f : Field) => enumVals c n f.ty) with
        | error _ => rw [hd] at h; cases h
        | ok doms =>
          rw [hd] at h; cases h
          intro x hx
          obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 hx
          rw [rename_struct]
          exact List.mem_map.2 ⟨_, fieldsClosed Field.ty (mapM_ok hd) fs hfs, rfl⟩
      · cases h
    · rename_i ts _
      cases hd : ts.mapM (enumVals c n) with
      | error _ => rw [hd] at h; cases h
      | ok doms =>
        rw [hd] at h; cases h
        intro x hx
        obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 hx
        rw [rename_tuple]
        exact List.mem_map.2 ⟨_, fieldsClosed id (mapM_ok hd) fs hfs, rfl⟩
    · cases h

theorem Renaming.Ok.inv {g : Renaming} {c : Ctx} (h : g.Ok c) : g.inv.Ok c := by
  refine ⟨h.within.inv, fun k v e => ?_, fun d nm names e i => ?_⟩
  · obtain ⟨hw, hv⟩ := h.consts k v e
    have := rename_inv g v hw
    rw [hv] at this
    exact ⟨hw, this⟩
  · have := h.atoms d nm names e (g.fi d i)
    rw [g.right] at this
    exact this.symm

/-- A domain that is a set closed under the renamings of the context is permuted by them. -/
theorem RD.closed {c : Ctx} (hok : g.Ok c) {xs : List Val} (hw : WF (.set xs))
    (hcl : ∀ {h : Renaming}, h.Ok c → ∀ x ∈ xs, x.rename h ∈ xs) :
    RD g (Dom.of c.perm xs) (Dom.of c.perm xs) := by
  obtain ⟨hwx, -, hs⟩ := wf_set.1 hw
  have nd : xs.Nodup := hs.imp fun {a b} h e => by subst e; exact cmp_lt_irrefl h
  have nd' : (xs.map (rename g)).Nodup :=
    List.pairwise_map.2 (nd.imp_of_mem fun ha hb hne e => hne (rename_inj g (hwx _ ha) (hwx _ hb) e))
  have p : xs.Perm (xs.map (rename g)) := (List.perm_ext_iff_of_nodup nd nd').2 fun a => by
    constructor
    · intro ha
      refine List.mem_map.2 ⟨a.rename g.inv, hcl hok.inv a ha, ?_⟩
      have := rename_inv g.inv a (hwx a ha)
      simpa using this
    · intro ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact hcl hok x hx
  refine ⟨rfl, p, fun ho => ?_, hwx⟩
  refine (map_eq_self fun x hx => ?_).symm
  refine rename_of_not_mentions hok.within x ?_ (hwx x hx)
  cases hv : mentions c.perm x
  · rfl
  · have : xs.any (mentions c.perm) = true := List.any_eq_true.2 ⟨x, hx, hv⟩
    simp [Dom.of, this] at ho

theorem rd_typeValsW {c : Ctx} (hok : g.Ok c) {n : Nat} {t : TyId} {xs : List Val}
    (h : typeValsW c n t = .ok xs) : RD g (Dom.of c.perm xs) (Dom.of c.perm xs) := by
  unfold typeValsW at h
  cases hx : typeVals c n t with
  | error e => rw [hx] at h; cases h
  | ok zs =>
    rw [hx] at h
    replace h : (match enumVals c n t with
      | .ok ys => if compatZ zs ys && cmpL zs ys == .eq && canon (.set zs) && compat (.set zs) (.set zs)
        then pure zs else fixedVals c.perm (pure zs)
      | .error _ => fixedVals c.perm (pure zs) : M (List Val)) = .ok xs := h
    split at h
    · rename_i ys he
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hz, hcmp⟩, hcan⟩, hcom⟩ := hc
        have e : xs = ys := eqL_of_cmp_eq _ _ (zipC_of_compatZ hz) hcmp
        subst e
        exact RD.closed hok ⟨hcan, hcom⟩ fun hh => enumVals_closed hh he
      · exact RD.fixed (fixedVals_ok hok.within h)
    · exact RD.fixed (fixedVals_ok hok.within h)

theorem rd_type {c : Ctx} (hok : g.Ok c) {n : Nat} {t : TyId} {xs : List Val}
    (h : typeValsS c n t = .ok xs) : RD g (Dom.of c.perm xs) (Dom.of c.perm xs) := by
  unfold typeValsS at h
  split at h
  · rename_i e
    cases n with
    | zero => cases h
    | succ n =>
      rw [typeVals] at h; simp only [e] at h
      cases h
      exact RD.fixed fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨wf_bool _, rfl⟩
  · rename_i lo hi e
    cases n with
    | zero => cases h
    | succ n =>
      rw [typeVals] at h; simp only [e] at h
      cases h1 : (c.consts[lo]?.getD default).asInt with
      | error _ => rw [h1] at h; cases h
      | ok a =>
        cases h2 : (c.consts[hi]?.getD default).asInt with
        | error _ => rw [h1, h2] at h; cases h
        | ok b =>
          rw [h1, h2] at h
          exact RD.fixed (rangeVals_int h)
  · rename_i d e
    split at h
    · rename_i nm names e2
      cases n with
      | zero => cases h
      | succ n =>
        rw [typeVals] at h; simp only [e, e2] at h
        cases h
        exact RD.atoms hok e2
    · exact rd_typeValsW hok h
  · exact rd_typeValsW hok h

/-! ### Outcomes -/

theorem optAll_rel {α α' β β' : Type} {R : β → β' → Prop} {F : α → Option β} {F' : α' → Option β'}
    {φ : α → α'} {l : List α} {l' : List α'} (hp : l'.Perm (l.map φ))
    (h : ∀ x ∈ l, RelO R (F x) (F' (φ x))) :
    RelO (fun ys ys' => ∃ zs, All₂ R ys zs ∧ ys'.Perm zs) (optAll F l) (optAll F' l') := by
  have A := optAll_map (R := R) (F := F) (F' := F') (φ := φ) h
  have B := optAll_perm (F := F') hp
  revert A B
  cases optAll F l <;> cases optAll F' (l.map φ) <;> cases optAll F' l' <;> intro A B <;> first
    | exact False.elim A
    | exact False.elim B
    | exact trivial
    | exact ⟨_, A, B⟩

theorem okOuts_append : ∀ (xs ys : Outs), okOuts (xs ++ ys) =
    match okOuts xs, okOuts ys with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | [], ys => by cases h : okOuts ys <;> simp [okOuts, h]
  | none :: _, _ => rfl
  | some (.err _ _) :: _, _ => rfl
  | some (.ok () s) :: xs, ys => by
    simp only [List.cons_append, okOuts, okOuts_append xs ys]
    cases okOuts xs <;> cases okOuts ys <;> rfl

theorem okOuts_flatMap {α : Type} (F : α → Outs) : ∀ l : List α,
    okOuts (l.flatMap F) = (optAll (fun x => okOuts (F x)) l).map List.flatten
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, okOuts_append, okOuts_flatMap F l]
    simp only [optAll]
    cases okOuts (F x) <;> cases optAll (fun x => okOuts (F x)) l <;> rfl

variable (g)

/-- Outcomes under a renaming: both fail, or the successors are the renamed ones in some order. -/
def ORel (os os' : Outs) : Prop := RelO (RC g false) (okOuts os) (okOuts os')

/-- Programs with related outcomes, from any states. -/
def PRel (p p' : Prog) : Prop := ∀ s s', ORel g (Act.eval 0 p s) (Act.eval 0 p' s')

/-- Results related by `R`; an error for an error. -/
def RelW {α β : Type} (R : α → β → Prop) (r : M α) (r' : M β) : Prop :=
  match r, r' with
  | .ok a, .ok b => R a b
  | .error _, .error _ => True
  | _, _ => False

variable {g}

theorem RelM.toW {α β : Type} {R : α → β → Prop} {r : M α} {r' : M β} (h : RelM R r r') :
    RelW R r r' := by
  cases r <;> cases r' <;> first | exact h | exact trivial

theorem ORel.collect {os os' : Outs} (h : ORel g os os') :
    RelM (RC g false) (collectS os) (collectS os') := by
  unfold collectS
  revert h
  unfold ORel
  cases okOuts os <;> cases okOuts os' <;> intro h <;> first
    | exact False.elim h
    | exact rfl
    | exact h

theorem PRel.fail (e e' : Err) : PRel g (Act.fail e) (Act.fail e') := fun _ _ => trivial

theorem PRel.none : PRel g Prog.none Prog.none :=
  fun _ _ => ⟨List.Perm.nil, fun _ => rfl, fun _ h => by cases h⟩

theorem PRel.set {v v' : Val} (h : RV g v v') : PRel g (Act.set v) (Act.set v') := by
  obtain ⟨rfl, hv⟩ := h
  exact fun _ _ => ⟨List.Perm.refl _, fun _ => rfl, fun x hx => by
    rw [List.mem_singleton.1 hx]; exact hv⟩

theorem PRel.lift {α β : Type} {R : α → β → Prop} {m : M α} {m' : M β} {k : α → Prog}
    {k' : β → Prog} (hm : RelW R m m') (h : ∀ a b, R a b → PRel g (k a) (k' b)) :
    PRel g (Prog.lift m k) (Prog.lift m' k') := by
  cases m <;> cases m'
  · exact PRel.fail _ _
  · exact False.elim hm
  · exact False.elim hm
  · exact h _ _ hm

theorem eval_oneOf {α : Type} (xs : List α) (k : α → Prog) (s : Val) :
    Act.eval 0 (Prog.oneOf xs k) s = xs.flatMap fun x => Act.eval 0 (k x) s := by
  show ((xs.map fun x => Out.ok x s).map some).flatMap
    (Act.evalK fun a s' => Act.eval 0 (k a) s') = _
  rw [List.map_map, List.flatMap_map]
  rfl

theorem PRel.oneOf {α α' : Type} {φ : α → α'} {xs : List α} {xs' : List α'} {k : α → Prog}
    {k' : α' → Prog} (hp : xs'.Perm (xs.map φ)) (h : ∀ x ∈ xs, PRel g (k x) (k' (φ x))) :
    PRel g (Prog.oneOf xs k) (Prog.oneOf xs' k') := by
  intro s s'
  unfold ORel
  rw [eval_oneOf, eval_oneOf, okOuts_flatMap, okOuts_flatMap]
  have := optAll_rel (R := RC g false) (F := fun x => okOuts (Act.eval 0 (k x) s))
    (F' := fun x => okOuts (Act.eval 0 (k' x) s')) hp fun x hx => h x hx s s'
  revert this
  cases optAll (fun x => okOuts (Act.eval 0 (k x) s)) xs <;>
    cases optAll (fun x => okOuts (Act.eval 0 (k' x) s')) xs' <;> intro this <;> first
    | exact False.elim this
    | exact trivial
    | skip
  obtain ⟨zs, hz, hp'⟩ := this
  exact RC.flatten (dord := false) hz hp' (fun h => by cases h) (fun h => by cases h)

theorem PRel.or {p p' q q' : Prog} (hp : PRel g p p') (hq : PRel g q q') :
    PRel g (Prog.or p q) (Prog.or p' q') :=
  PRel.oneOf (φ := id) (List.Perm.refl _) fun b _ => by cases b <;> assumption

/-- `mapM` over a permuted domain: an error for an error, the answers in some order. -/
theorem relW_mapM {f f' : Val → M Val} {xs xs' : List Val} (hp : xs'.Perm (xs.map (rename g)))
    (h : ∀ x ∈ xs, RelM (RV g) (f x) (f' (x.rename g))) :
    RelW (RC g false) (xs.mapM f) (xs'.mapM f') := by
  have key : ∀ {f : Val → M Val} (l : List Val),
      match optAll (fun x => (f x).toOption) l with
      | some ys => l.mapM f = .ok ys
      | none => ∃ e, l.mapM f = .error e := by
    intro f l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.mapM_cons]
      simp only [optAll]
      revert ih
      cases f x <;> cases optAll (fun x => (f x).toOption) l <;> intro ih
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨e, ih⟩ := ih; exact ⟨e, by rw [ih]; rfl⟩
      · show (_ >>= _) = _; rw [ih]; rfl
  have := optAll_rel (R := RV g) (F := fun x => (f x).toOption) (F' := fun x => (f' x).toOption)
    hp fun x hx => by
      have := h x hx
      revert this
      cases f x <;> cases f' (x.rename g) <;> intro this <;> first
        | exact this
        | exact trivial
  have k1 := key (f := f) xs
  have k2 := key (f := f') xs'
  revert this k1 k2
  cases optAll (fun x => (f x).toOption) xs <;> cases optAll (fun x => (f' x).toOption) xs' <;>
    intro this k1 k2
  · obtain ⟨e1, k1⟩ := k1; obtain ⟨e2, k2⟩ := k2; rw [k1, k2]; trivial
  · exact False.elim this
  · exact False.elim this
  · obtain ⟨zs, hz, hp'⟩ := this
    obtain ⟨rfl, hw⟩ := All₂.rel hz
    rw [k1, k2]
    exact ⟨hp', (fun h => by cases h), hw⟩

/-! ### Steps -/

variable (g)

/-- The meaning of expressions commutes with the renaming. -/
structure SemRel (S S' : Sem) : Prop where
  eval : ∀ env env' e, RE g env env' → RelM (RV g) (S.eval env e) (S'.eval env' e)
  evals : ∀ env env' es, RE g env env' → RelM (RL g) (S.evals env es) (S'.evals env' es)
  domain : ∀ env env' d, RE g env env' → RelM (RC g false) (S.domain env d) (S'.domain env' d)
  call : ∀ a vals vals', RL g vals vals' → RelM (RC g false) (S.call a vals) (S'.call a vals')

variable {g}

mutual
theorem stepD_rel {S S' : Sem} (h : SemRel g S S') :
    ∀ (env env' : Env) (st : Step), st.patsOk = true → RE g env env' →
      PRel g (stepD S env st) (stepD S' env' st)
  | _, _, .yield e, _, he => PRel.lift (h.eval _ _ e he).toW fun _ _ hv => PRel.set hv
  | _, _, .stop, _, _ => PRel.none
  | _, _, .let_ l v k, hp, he => PRel.lift (h.eval _ _ v he).toW fun _ _ hv =>
      stepD_rel h _ _ k (by simpa only [Step.patsOk] using hp) (he.put hv l)
  | _, _, .oneOf l d k, hp, he => PRel.lift (h.domain _ _ d he).toW fun xs xs' hx =>
      PRel.oneOf hx.1 fun x hxm =>
        stepD_rel h _ _ k (by simpa only [Step.patsOk] using hp) (he.put ⟨rfl, hx.2.2 x hxm⟩ l)
  | _, _, .any bs, hp, he => anyD_rel h _ _ bs (by simpa only [Step.patsOk] using hp) he
  | env, env', .ite cnd t f, hp, he => by
    simp only [Step.patsOk, Bool.and_eq_true] at hp
    refine PRel.lift (R := Eq) (RelM.bind (h.eval _ _ cnd he) fun a b hab => ?_).toW
      fun b b' e => ?_
    · obtain ⟨rfl, -⟩ := hab; exact rel_asBool g a
    · subst e
      cases b
      · exact stepD_rel h _ _ f hp.2 he
      · exact stepD_rel h _ _ t hp.1 he
  | _, _, .match_ s arms, hp, he => PRel.lift (h.eval _ _ s he).toW fun v v' hv => by
      obtain ⟨rfl, hv⟩ := hv
      exact armsD_rel h _ _ v hv arms (by simpa only [Step.patsOk] using hp) he
  | _, _, .bind l a args k, hp, he => PRel.lift (h.evals _ _ args he).toW fun vals vals' hvals =>
      PRel.lift (h.call a _ _ hvals).toW fun ss ss' hs => PRel.oneOf hs.1 fun s hsm =>
        stepD_rel h _ _ k (by simpa only [Step.patsOk] using hp) (he.put ⟨rfl, hs.2.2 s hsm⟩ l)
  | _, _, .random l d o, _, he => PRel.lift (h.domain _ _ d he).toW fun xs xs' hx =>
      PRel.lift (relW_mapM hx.1 fun x hxm => h.eval _ _ o (he.put ⟨rfl, hx.2.2 x hxm⟩ l))
        fun vs vs' hvs => PRel.oneOf hvs.1 fun v hvm => PRel.set ⟨rfl, hvs.2.2 v hvm⟩

theorem anyD_rel {S S' : Sem} (h : SemRel g S S') :
    ∀ (env env' : Env) (bs : List Step), Step.patsOkL bs = true → RE g env env' →
      PRel g (anyD S env bs) (anyD S' env' bs)
  | _, _, [], _, _ => PRel.none
  | _, _, b :: bs, hp, he => by
    simp only [Step.patsOkL, Bool.and_eq_true] at hp
    exact PRel.or (stepD_rel h _ _ b hp.1 he) (anyD_rel h _ _ bs hp.2 he)

theorem armsD_rel {S S' : Sem} (h : SemRel g S S') :
    ∀ (env env' : Env) (v : Val), WF v → ∀ arms : List (Pattern × Step),
      Step.patsOkA arms = true → RE g env env' →
      PRel g (armsD S env v arms) (armsD S' env' (v.rename g) arms)
  | _, _, _, _, [], _, _ => PRel.fail _ _
  | env, env', v, hv, (p, k) :: arms, hp, he => by
    simp only [Step.patsOkA, Bool.and_eq_true] at hp
    show PRel g (match matchPat p v env with
        | some e => stepD S e k | none => armsD S env v arms)
      (match matchPat p (v.rename g) env' with
        | some e => stepD S' e k | none => armsD S' env' (v.rename g) arms)
    rcases matchPat_rel g p hp.1.1 hv he with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h3⟩
    · rw [h1, h2]; exact armsD_rel h _ _ v hv arms hp.2 he
    · rw [h1, h2]; exact stepD_rel h _ _ k hp.1.2 h3
end

theorem actionD_rel {S S' : Sem} (h : SemRel g S S') {c : Ctx} {a : ActionId}
    {args args' : List Val} (hargs : RL g args args') (hok : c.actionOk a = true) :
    PRel g (actionD S c a args) (actionD S' c a args') := by
  obtain ⟨rfl, hw⟩ := hargs
  unfold actionD
  unfold Ctx.actionOk at hok
  cases e : c.prog.actions[a]? with
  | none => exact PRel.fail _ _
  | some act =>
    rw [e] at hok
    dsimp only
    rw [List.length_map]
    split
    · exact PRel.fail _ _
    · exact stepD_rel h _ _ act.body hok (RE.ofArgs ⟨rfl, hw⟩ _)

theorem RC.single {ord : Bool} {a b : Val} (h : RV g a b) : RC g ord [a] [b] := by
  obtain ⟨rfl, ha⟩ := h
  exact ⟨List.Perm.refl _, fun _ => rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact ha⟩

theorem RC.nil {ord : Bool} : RC g ord [] [] :=
  ⟨List.Perm.nil, fun _ => rfl, fun _ h => by cases h⟩

/-! ### One budget step -/

variable (g)

/-- Everything under a symmetry at budget `n` commutes with the renaming. -/
structure EqAt (c : Ctx) (n : Nat) : Prop where
  eval : ∀ fuel env env' e, RE g env env' →
    RelM (RV g) (evalS n c fuel env e) (evalS n c fuel env' e)
  evals : ∀ fuel env env' es, RE g env env' →
    RelM (RL g) (evalsS n c fuel env es) (evalsS n c fuel env' es)
  domain : ∀ fuel env env' d, RE g env env' →
    RelM (RD g) (domainS n c fuel env d) (domainS n c fuel env' d)
  quant : ∀ fuel env env' ex bs body, RE g env env' →
    RelM Eq (quantS n c fuel env ex bs body) (quantS n c fuel env' ex bs body)
  combos : ∀ fuel env env' ord bs f f', RE g env env' →
    (∀ e e', RE g e e' → RelM (RC g ord) (f e) (f' e')) →
    RelM (RC g ord) (combosS n c fuel env ord bs f) (combosS n c fuel env' ord bs f')
  outs : ∀ fuel a args args', RL g args args' →
    ORel g (outsS n c fuel a args) (outsS n c fuel a args')

variable {g}

theorem semS_rel {c : Ctx} {n : Nat} (ih : EqAt g c n) (fuel : Nat) :
    SemRel g (semS n c fuel) (semS n c fuel) :=
  ⟨ih.eval fuel, ih.evals fuel,
    fun env env' d he => RelM.bind (ih.domain fuel env env' d he) fun _ _ hd =>
      ⟨hd.2.1, (fun h => by cases h), hd.2.2.2⟩,
    fun a _ _ hv => (ih.outs fuel a _ _ hv).collect⟩

theorem eqAt_zero (c : Ctx) : EqAt g c 0 := by
  refine ⟨fun _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_⟩
  · rw [evalS, evalS]; exact rfl
  · rw [evalsS, evalsS]; exact rfl
  · rw [domainS, domainS]; exact rfl
  · rw [quantS, quantS]; exact rfl
  · rw [combosS, combosS]; exact rfl
  · rw [outsS, outsS]; exact trivial

theorem eqAt_succ {c : Ctx} (hok : g.Ok c) {n : Nat} (ih : EqAt g c n) : EqAt g c (n + 1) := by
  have ihE := ih.eval
  have ihEs := ih.evals
  have ihD := ih.domain
  have ihQ := ih.quant
  have ihC := ih.combos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel env env' e he
    cases e with
    | mk kind info =>
      have e1 := evalS.eq_def (n + 1) c fuel env (.mk kind info)
      have e2 := evalS.eq_def (n + 1) c fuel env' (.mk kind info)
      dsimp only at e1 e2
      rw [e1, e2]
      clear e1 e2
      apply RelM.check
      split
      all_goals (try dsimp only)
      case h_1 => exact rel_bool g _
      case h_2 => exact rel_chk g _
      case h_3 =>
        split
        · exact rfl
        · rename_i t i h
          exact ⟨by rw [rename_atom, hok.within t (by simpa using h)], rfl⟩
      case h_4 =>
        rename_i k
        cases e : c.consts[k]? with
        | none => exact rfl
        | some v =>
          obtain ⟨hw, hf⟩ := hok.consts _ _ e
          exact ⟨hf.symm, hw.1⟩
      case h_5 =>
        rename_i l
        rcases he.get l with ⟨h1, h2⟩ | ⟨v, h1, h2, hw⟩
        · rw [h1, h2]; exact rfl
        · rw [h1, h2]; exact ⟨rfl, hw.1⟩
      case h_6 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        exact rel_fieldVals g ha _
      case h_7 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        exact rel_componentVals g ha _
      case h_8 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        refine RelM.bind (ihE _ _ _ _ he) fun b b' hb => ?_
        obtain ⟨rfl, hb⟩ := hb
        exact rel_indexS g ha hb
      case h_9 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        refine RelM.bind (rel_asBool g a) fun b b' e => ?_
        subst e; exact ⟨rfl, rfl⟩
      case h_10 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        refine RelM.bind (rel_asInt g a) fun b b' e => ?_
        subst e; exact rel_chk g _
      case h_11 | h_12 | h_13 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        refine RelM.bind (rel_asBool g a) fun b b' e => ?_
        subst e
        split
        all_goals first
          | exact ⟨rfl, rfl⟩
          | (refine RelM.bind (ihE _ _ _ _ he) fun x x' hx => ?_
             obtain ⟨rfl, hx⟩ := hx
             refine RelM.bind (rel_asBool g x) fun y y' e => ?_
             subst e; exact ⟨rfl, rfl⟩)
      case h_14 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        refine RelM.bind (ihE _ _ _ _ he) fun b b' hb => ?_
        obtain ⟨rfl, hb⟩ := hb
        exact rel_binaryS g _ ha hb
      case h_15 =>
        rename_i a
        have := ihE fuel env env' a he
        revert this
        cases evalS n c fuel env a <;> cases evalS n c fuel env' a <;> intro this
        · have e : _ = _ := this
          subst e
          rename_i e
          cases e <;> first | exact rfl | exact ⟨rfl, rfl⟩
        · exact False.elim this
        · exact False.elim this
        · exact ⟨this.1, this.2.1⟩
      case h_16 => exact rfl
      case h_17 => exact rfl
      case h_18 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        obtain ⟨rfl, hw⟩ := hvs
        exact rel_builtinS g hok.within _ hw
      case h_19 =>
        rename_i f args
        cases c.prog.fns[f]? with
        | none => exact rfl
        | some fn =>
          dsimp only
          refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
          obtain ⟨rfl, hw⟩ := hvs
          rw [List.length_map]
          have key : ∀ fuel', RelM (RV0 g)
              (if (vs.length != fn.params || decide (fn.params > fn.locals.length)) = true then do
                  unsup (toString "function " ++ toString f ++ toString " takes " ++
                    toString fn.params ++ toString " arguments, given " ++ toString vs.length)
                  evalS n c fuel' (Env.ofArgs vs fn.locals.length) fn.body
                else evalS n c fuel' (Env.ofArgs vs fn.locals.length) fn.body)
              (if (vs.length != fn.params || decide (fn.params > fn.locals.length)) = true then do
                  unsup (toString "function " ++ toString f ++ toString " takes " ++
                    toString fn.params ++ toString " arguments, given " ++ toString vs.length)
                  evalS n c fuel' (Env.ofArgs (vs.map (rename g)) fn.locals.length) fn.body
                else evalS n c fuel' (Env.ofArgs (vs.map (rename g)) fn.locals.length) fn.body) := by
            intro fuel'
            split
            · exact rfl
            · exact RelM.weaken g (ihE _ _ _ _ (RE.ofArgs ⟨rfl, hw⟩ _))
          split
          · split
            · exact rfl
            · exact key _
          · exact key _
      case h_20 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        obtain ⟨rfl, ha⟩ := ha
        refine RelM.bind (rel_asBool g a) fun b b' e => ?_
        subst e
        split <;> exact RelM.weaken g (ihE _ _ _ _ he)
      case h_21 =>
        rename_i s arms
        refine RelM.bind (ihE _ _ _ _ he) fun v v' hv => ?_
        obtain ⟨rfl, hv⟩ := hv
        refine RelM.need rfl fun hn => ?_
        rcases findArm_rel g hv he arms hn with ⟨h1, h2⟩ | ⟨e, e', b, h1, h2, h3⟩
        · rw [h1, h2]; exact rfl
        · rw [h1, h2]; exact RelM.weaken g (ihE _ _ _ b h3)
      case h_22 =>
        refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
        exact RelM.weaken g (ihE _ _ _ _ (he.put ha _))
      case h_23 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        obtain ⟨rfl, hw⟩ := hvs
        exact rel_struct g _ hw
      case h_24 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        obtain ⟨rfl, hw⟩ := hvs
        exact rel_ctor g _ _ hw
      case h_25 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        obtain ⟨rfl, hw⟩ := hvs
        exact rel_tuple g hw
      case h_26 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        obtain ⟨rfl, hw⟩ := hvs
        exact rel_setLitS g hw
      case h_27 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        obtain ⟨rfl, hw⟩ := hvs
        exact rel_seq g hw
      case h_28 =>
        refine RelM.bind (RelM.forIn (R := RMS (g := g)) (fun x out out' ho => ?_) _ _ _
          ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), List.Pairwise.nil⟩)
          fun out out' ho => ho.done
        have e := ho.1
        subst e
        refine RelM.bind (ihE _ _ _ _ he) fun k k' hk => ?_
        obtain ⟨rfl, hk⟩ := hk
        refine RelM.need (all_compat_renMap g) fun hc => ?_
        have hK := ho.keyOk hk hc
        rw [lookup_rename g hK]
        cases lookup k out with
        | some _ => exact rfl
        | none =>
          refine RelM.bind (ihE _ _ _ _ he) fun v v' hv => ?_
          obtain ⟨rfl, hv⟩ := hv
          exact ho.put hk hv hc
      case h_29 =>
        refine RelM.bind (ihE _ _ _ _ he) fun cur cur' hcur => ?_
        refine RelM.bind (RelM.forIn (R := RV g) (fun x cur cur' hc => ?_) _ _ _ hcur)
          fun a b hab => ⟨hab.1, hab.2.1⟩
        refine RelM.bind (RelM.mapM (φ := PathV.ren g) (I := PathV.WF) (fun p => ?_) x.1)
          fun pv pv' hpv => ?_
        · cases p with
          | field i => exact ⟨rfl, trivial⟩
          | component i => exact ⟨rfl, trivial⟩
          | index k =>
            refine RelM.bind (ihE _ _ _ _ he) fun a a' ha => ?_
            obtain ⟨rfl, ha⟩ := ha
            exact ⟨rfl, ha⟩
        · refine RelM.bind (ihE _ _ _ _ he) fun v v' hv => ?_
          obtain ⟨rfl, hv⟩ := hv
          obtain ⟨rfl, hc⟩ := hc
          obtain ⟨rfl, hpv⟩ := hpv
          exact RelM.bind (rel_updateS g hpv hc hv) fun a b hab => hab
      case h_30 =>
        refine RelM.bind (ihQ _ _ _ _ _ _ he) fun b b' e => ?_
        subst e; exact ⟨rfl, rfl⟩
      case h_31 =>
        rename_i l d body
        refine RelM.bind (ihD _ _ _ _ he) fun dom dom' hd => ?_
        refine RelM.bind (rel_allS
          (R := Rel (fun p : Val × Bool => (p.1.rename g, p.2)) fun p => WF p.1) hd.2.1
          fun x hx => ?_) fun ms ms' hm => ?_
        · refine RelM.bind (ihE _ _ _ _ (he.put ⟨rfl, hd.2.2.2 x hx⟩ l)) fun a a' ha => ?_
          obtain ⟨rfl, -⟩ := ha
          refine RelM.bind (rel_asBool g a) fun b b' e => ?_
          subst e; exact ⟨rfl, hd.2.2.2 x hx⟩
        · obtain ⟨zs, hz, hp, hq, -⟩ := hm
          rw [hd.1]
          exact RelM.weaken g (rel_chooseS (RC.matches hz hp fun h => hq (hd.2.2.1 h)))
      case h_32 =>
        rename_i bs filter v
        refine RelM.bind (ihC _ _ _ false bs _ _ he fun e e' hee => ?_) fun vals vals' hv =>
          rel_setOfS hv
        cases filter with
        | none => exact RelM.bind (ihE _ _ _ _ hee) fun a b hab => RC.single hab
        | some f =>
          refine RelM.bind (ihE _ _ _ _ hee) fun a a' ha => ?_
          obtain ⟨rfl, ha⟩ := ha
          refine RelM.bind (rel_asBool g a) fun b b' e => ?_
          subst e
          split
          · exact RelM.bind (ihE _ _ _ _ hee) fun a b hab => RC.single hab
          · exact RC.nil
      case h_33 =>
        rename_i bs filter v
        refine RelM.bind (ihC _ _ _ true bs _ _ he fun e e' hee => ?_) fun vals vals' hv => ?_
        · cases filter with
          | none => exact RelM.bind (ihE _ _ _ _ hee) fun a b hab => RC.single hab
          | some f =>
            refine RelM.bind (ihE _ _ _ _ hee) fun a a' ha => ?_
            obtain ⟨rfl, ha⟩ := ha
            refine RelM.bind (rel_asBool g a) fun b b' e => ?_
            subst e
            split
            · exact RelM.bind (ihE _ _ _ _ hee) fun a b hab => RC.single hab
            · exact RC.nil
        · have e := hv.2.1 rfl
          subst e
          exact rel_seq g hv.2.2
      case h_34 =>
        exact RelM.bind (ihC _ _ _ false _ _ _ he fun e e' hee =>
          RelM.bind (ihE _ _ _ _ hee) fun a b hab => RC.single hab) fun vals vals' hv => rel_sumS hv
      case h_35 =>
        rename_i l d v
        refine RelM.bind (ihD _ _ _ _ he) fun dom dom' hd => ?_
        refine RelM.need (strictL_rel hd.2) fun hn => ?_
        refine RelM.bind (rel_allS (R := Rel (renE g) fun e => WF e.1 ∧ WF e.2) hd.2.1
          fun x hx => RelM.bind (ihE _ _ _ _ (he.put ⟨rfl, hd.2.2.2 x hx⟩ l)) fun a b hab => ?_)
          fun es es' hes => ?_
        · obtain ⟨rfl, ha⟩ := hab
          exact ⟨rfl, hd.2.2.2 x hx, ha⟩
        · obtain ⟨zs, hz, hp, -, s1, s2⟩ := hes
          exact rel_mkMap hz hp (by rw [keys_of_all s1]; exact hn)
            (by rw [keys_of_all s2, strictL_rel hd.2]; exact hn)
      case h_36 =>
        refine RelM.bind (ihEs _ _ _ _ he) fun vs vs' hvs => ?_
        refine RelM.bind (ih.outs _ _ _ _ hvs).collect fun ss ss' hs => ?_
        have := hs.1.length_eq
        rw [List.length_map] at this
        cases ss <;> cases ss' <;> first
          | exact ⟨rfl, rfl⟩
          | simp at this
      case h_37 => exact rfl
  · intro fuel env env' es he
    rw [evalsS, evalsS]
    exact RelM.mapM (fun e => ihE fuel env env' e he) es
  · intro fuel env env' d he
    cases d with
    | set e =>
      rw [domainS, domainS]
      refine RelM.bind (ihE _ _ _ e he) fun v v' hv => ?_
      obtain ⟨rfl, hv⟩ := hv
      cases v <;> try exact rfl
      rw [rename_set]
      exact RD.ofSet hok.within hv
    | type t =>
      rw [domainS, domainS]
      cases h : typeValsS c (n + 1) t with
      | error e => exact rfl
      | ok xs => exact rd_type hok h
    | seq e =>
      rw [domainS, domainS]
      refine RelM.bind (ihE _ _ _ e he) fun v v' hv => ?_
      obtain ⟨rfl, hv⟩ := hv
      cases v <;> try exact rfl
      rw [rename_seq]
      exact RD.ofSeq hv
  · intro fuel env env' ex bs body he
    cases bs with
    | nil =>
      rw [quantS, quantS]
      refine RelM.bind (ihE _ _ _ body he) fun v v' hv => ?_
      obtain ⟨rfl, -⟩ := hv
      exact rel_asBool g v
    | cons b rest =>
      obtain ⟨l, d⟩ := b
      rw [quantS, quantS]
      refine RelM.bind (ihD _ _ _ d he) fun dom dom' hd => ?_
      refine RelM.bind (rel_allS hd.2.1 fun x hx => ihQ fuel _ _ ex rest body
        (he.put ⟨rfl, hd.2.2.2 x hx⟩ l)) fun rs rs' hr => ?_
      obtain ⟨zs, hz, hp, -⟩ := hr
      rw [← All₂.eq hz] at hp
      show (if ex then rs.any id else rs.all id) = (if ex then rs'.any id else rs'.all id)
      rw [hp.any_eq, hp.all_eq]
  · intro fuel env env' ord bs f f' he hf
    cases bs with
    | nil => rw [combosS, combosS]; exact hf _ _ he
    | cons b rest =>
      obtain ⟨l, d⟩ := b
      rw [combosS, combosS]
      refine RelM.bind (ihD _ _ _ d he) fun dom dom' hd => ?_
      refine RelM.need (by rw [hd.1]) fun hn => ?_
      refine RelM.bind (rel_allS hd.2.1 fun x hx => ihC fuel _ _ ord rest f f'
        (he.put ⟨rfl, hd.2.2.2 x hx⟩ l) hf) fun ps ps' hr => ?_
      obtain ⟨zs, hz, hp, hq, -⟩ := hr
      refine RC.flatten (dord := dom.ord) hz hp (fun h => hq (hd.2.2.1 h)) fun h => ?_
      rw [h] at hn; simpa using hn
  · intro fuel a args args' hargs
    rw [outsS_succ, outsS_succ]
    split
    · exact actionD_rel (semS_rel ih fuel) hargs (by assumption) default default
    · exact trivial

theorem eqAt {c : Ctx} (hok : g.Ok c) : ∀ n, EqAt g c n
  | 0 => eqAt_zero c
  | n + 1 => eqAt_succ hok (eqAt hok n)

/-! ### Equivariance -/

theorem RelM.eq_map {α β : Type} {φ : α → β} {I : α → Prop} {r : M α} {r' : M β}
    (h : RelM (Rel φ I) r r') : r' = r.map φ ∧ ∀ a, r = .ok a → I a := by
  cases r <;> cases r'
  · exact ⟨congrArg _ (Eq.symm h), fun _ e => by cases e⟩
  · exact False.elim h
  · exact False.elim h
  · exact ⟨congrArg _ h.1, fun _ e => by cases e; exact h.2⟩

theorem RelM.eq {α : Type} {r r' : M α} (h : RelM Eq r r') : r' = r := by
  cases r <;> cases r'
  · exact congrArg _ (Eq.symm h)
  · exact False.elim h
  · exact False.elim h
  · exact congrArg _ (Eq.symm h)

section equivariance

variable {c : Ctx} (hok : g.Ok c)
include hok

/-- **Equivariance.** Under a symmetry, the value of an expression in the renamed environment
is the renamed value, and an error is the same error. -/
theorem evalS_rename (n fuel : Nat) {env : Env} (he : ∀ v ∈ env, WF v) (e : Expr) :
    evalS n c fuel (env.map (rename g)) e = (evalS n c fuel env e).map (rename g) :=
  ((eqAt hok n).eval fuel env _ e ⟨rfl, he⟩).eq_map.1

/-- The values of the evaluator under a symmetry are well-formed. -/
theorem evalS_wf {n fuel : Nat} {env : Env} (he : ∀ v ∈ env, WF v) {e : Expr} {v : Val}
    (h : evalS n c fuel env e = .ok v) : WF v :=
  ((eqAt hok n).eval fuel env _ e ⟨rfl, he⟩).eq_map.2 v h

/-- **Equivariance, for actions.** The successors of `action` on the renamed arguments are
the renamed successors, in some order; a failure for a failure, with the same error. -/
theorem runActionS_rename (fuel : Nat) (a : ActionId) {args : List Val} (ha : ∀ v ∈ args, WF v) :
    RelM (RC g false) (runActionS c fuel a args) (runActionS c fuel a (args.map (rename g))) :=
  ((eqAt hok budget).outs fuel a args _ ⟨rfl, ha⟩).collect

/-- The successors of the renamed state are the renamed successors, in some order. -/
theorem successorsS_rename {s : Val} (hs : WF s) :
    RelM (RC g false) (c.successorsS s) (c.successorsS (s.rename g)) :=
  runActionS_rename hok maxDepth _ (args := [s]) fun v hv => by
    rw [List.mem_singleton.1 hv]; exact hs

/-- The initial states are closed under the renaming. -/
theorem initStatesS_rename : RelM (RC g false) c.initStatesS c.initStatesS :=
  runActionS_rename hok maxDepth _ (args := []) fun _ h => by cases h

/-- A predicate of the model has the same answer on the renamed state. -/
theorem predicateS_rename (f : FnId) {s : Val} (hs : WF s) :
    c.predicateS f (s.rename g) = c.predicateS f s := by
  unfold Ctx.predicateS
  cases c.prog.fns[f]? with
  | none => rfl
  | some fn =>
    refine RelM.eq (RelM.bind ((eqAt hok budget).eval maxDepth _ _ fn.body
      ((RE.new _).put ⟨rfl, hs⟩ 0)) fun v v' hv => ?_)
    obtain ⟨rfl, -⟩ := hv
    exact rel_asBool g v

/-! ### What a search over orbit representatives may use

With `SpockIR.SymAgree`: if the evaluator under a symmetry answers on a state, then the plain
evaluator's successors of the renamed state are the renamed successors. -/

/-- **Successors of a renamed state.** If the evaluator under a symmetry finds the successors
`l` of a well-formed `s`, then `l` are the plain evaluator's successors of `s`, each is
well-formed, and the plain evaluator's successors of the renamed `s` are a permutation of the
renamed `l`. -/
theorem successors_rename {s : Val} (hs : WF s) {l : List Val} (h : c.successorsS s = .ok l) :
    c.successors s = .ok l ∧ (∀ x ∈ l, WF x) ∧
      ∃ l', c.successors (s.rename g) = .ok l' ∧ l'.Perm (l.map (rename g)) := by
  have r := successorsS_rename hok hs
  rw [h] at r
  cases h' : c.successorsS (s.rename g) with
  | error e => rw [h'] at r; exact False.elim r
  | ok l' =>
    rw [h'] at r
    exact ⟨successorsS_ok h, r.2.2, l', successorsS_ok h', r.1⟩

/-- A step from the renamed state is the renaming of a step from the state. -/
theorem successors_rename_mem {s : Val} (hs : WF s) {l : List Val} (h : c.successorsS s = .ok l) :
    ∃ l', c.successors (s.rename g) = .ok l' ∧ ∀ t, t ∈ l' ↔ ∃ x ∈ l, t = x.rename g := by
  obtain ⟨-, -, l', h', p⟩ := successors_rename hok hs h
  refine ⟨l', h', fun t => ?_⟩
  rw [p.mem_iff, List.mem_map]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

/-- **The relativized `LiveSym.succ_mem`.** A successor of the renamed state, renamed back,
is a successor of the state. -/
theorem successors_rename_inv {s : Val} (hs : WF s) {l : List Val} (h : c.successorsS s = .ok l) :
    ∃ l', c.successors (s.rename g) = .ok l' ∧ ∀ t ∈ l', t.rename g.inv ∈ l := by
  obtain ⟨-, hw, -⟩ := successors_rename hok hs h
  obtain ⟨l', h', hm⟩ := successors_rename_mem hok hs h
  refine ⟨l', h', fun t ht => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (hm t).1 ht
  rw [rename_inv g x (hw x hx)]; exact hx

/-- The initial states the evaluator under a symmetry finds are the plain evaluator's, each
well-formed, and closed under the renaming. -/
theorem initStates_rename {l : List Val} (h : c.initStatesS = .ok l) :
    c.initStates = .ok l ∧ (∀ x ∈ l, WF x) ∧ ∀ x ∈ l, x.rename g ∈ l := by
  have r := initStatesS_rename hok
  rw [h] at r
  exact ⟨initStatesS_ok h, r.2.2, fun x hx => r.1.mem_iff.2 (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

/-- A predicate that answers under a symmetry has the plain evaluator's answer on every
renaming of the state. -/
theorem predicate_rename (f : FnId) {s : Val} (hs : WF s) {b : Bool}
    (h : c.predicateS f s = .ok b) : c.predicate f (s.rename g) = .ok b :=
  predicateS_ok (by rw [predicateS_rename hok f hs]; exact h)

end equivariance

/-! ### Why the checks

The plain evaluator is not equivariant on ill-typed operands: the order compares atoms by
index and ignores their types. Atoms `0` of two types are equal to `==`; after exchanging
atoms `0` and `1` of the first type they are not. The evaluator under a symmetry refuses the
comparison (`binaryS` checks `compat`). -/

/-- Exchange `0` and `1`. -/
def swap01 (i : Nat) : Nat := if i = 0 then 1 else if i = 1 then 0 else i

theorem swap01_swap01 (i : Nat) : swap01 (swap01 i) = i := by
  unfold swap01
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1]

/-- The renaming that exchanges atoms `0` and `1` of type `0`. -/
def swapType0 : Renaming where
  f t i := if t = 0 then swap01 i else i
  fi t i := if t = 0 then swap01 i else i
  left t i := by by_cases h : t = 0 <;> simp [h, swap01_swap01]
  right t i := by by_cases h : t = 0 <;> simp [h, swap01_swap01]

example : binaryVals .eq (.atom 0 0) (.atom 1 0) = .ok (.bool true) ∧
    binaryVals .eq ((Val.atom 0 0).rename swapType0) ((Val.atom 1 0).rename swapType0) =
      .ok (.bool false) ∧
    binaryS .eq (.atom 0 0) (.atom 1 0) = unsup "operands of two types" := by
  exact ⟨rfl, rfl, rfl⟩

end SpockIR
