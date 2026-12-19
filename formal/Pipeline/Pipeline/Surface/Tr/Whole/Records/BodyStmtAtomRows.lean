import Pipeline.Surface.Tr.Whole.Records.BodyStmtAtoms

/-! F0019, #440. Only struct and variant declarations replace an
allocated row. Selection separates their keys from atom owners. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.AtomRows
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyExpr.Lexical (Keeps)
open BodyHistory
open Log (forMembers)

variable {b s t : St} {u : Nat} {α : Type} {f : M α}

/-- Keep only the rows identified by the original atom assignments.
Constructor installation may write the other rows in place. -/
def Fixed (b : St) (u : Nat) (s : St) : Prop :=
  s.units = b.units ∧ s.cur = u ∧ s.names = b.names ∧ s.atoms = b.atoms ∧
    ∀ id, Row b.units b id → s.types[id]? = b.types[id]?

theorem Fixed.start (s : St) : Fixed s s.cur s := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Fixed.registered (h : Fixed b u s) (pre : Registered b.units b) :
    Registered b.units s := by
  refine ⟨h.1,?_⟩
  intro key entries id i hit mem
  rw [h.2.2.2.1] at hit
  have row := pre.rows hit mem
  unfold Row
  rw [h.2.2.2.2 id row]
  exact row

private theorem stable (pass : Pass.Safe f) (log : Log.Safe f) :
    Keeps (Fixed b u) f := by
  intro s pre a t run
  have tbl := pass.tables run
  refine ⟨tbl.units.trans pre.1,(pass.progress (b := true) run).cur.trans pre.2.1,
    tbl.names.trans pre.2.2.1,(log.run run).atoms.trans pre.2.2.2.1,?_⟩
  intro id row
  have eq := pre.2.2.2.2 id row
  obtain ⟨_,_,slot,_⟩ := row
  exact (tbl.rows id (Array.getElem?_eq_some_iff.mp (eq.trans slot)).choose).trans eq

theorem Keep.unit : Keeps (Fixed b u) (Check.unit) :=
  stable (Pass.Safe.unit) (Log.Safe.unit)
theorem Keep.q {x} : Keeps (Fixed b u) (Check.q x) :=
  stable (Pass.Safe.q _) (Log.Safe.q _)
theorem Keep.ty {x} : Keeps (Fixed b u) (Check.ty x) :=
  stable (Pass.Safe.ty _) (Log.Safe.ty _)
theorem Keep.namedType {x} : Keeps (Fixed b u) (Check.namedType x) :=
  stable (Pass.Safe.namedType _) (Log.Safe.namedType _)
theorem Keep.fields {x} : Keeps (Fixed b u) (Check.fields x) :=
  stable (Pass.Safe.fields _) (Log.Safe.fields _)
theorem Keep.builtinHead {x} : Keeps (Fixed b u) (Check.builtinHead x) :=
  stable (Pass.Safe.builtinHead _) (Log.Safe.builtinHead _)
theorem Keep.monoImpl {x} : Keeps (Fixed b u) (Check.monoImpl x) :=
  stable (Pass.Safe.monoImpl _) (Log.Safe.monoImpl _)
theorem Keep.fnItems : Keeps (Fixed b u) (Check.fnItems) :=
  stable (Pass.Safe.fnItems) (Log.Safe.fnItems)
theorem Keep.callableKey {x y z} : Keeps (Fixed b u) (Check.callableKey x y z) :=
  stable (Pass.Safe.callableKey _ _ _) (Log.Safe.callableKey _ _ _)
theorem Keep.structFields {x} : Keeps (Fixed b u) (Check.structFields x) :=
  stable (Pass.Safe.structFields _) (Log.Safe.structFields _)

theorem Keep.withSelfTy {x te} : Keeps (Fixed b u) (Check.withSelfTy x (Check.ty te)) :=
  stable (by checker_effect) (by check_log)

theorem Keep.inUnit {i} (inside : Keeps (Fixed b i) f) :
    Keeps (Fixed b u) (Check.inUnit i f) := by
  intro s pre a t run
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect run
  have h := inside (s := {s with cur := i}) ⟨pre.1,rfl,pre.2.2⟩ body
  exact ⟨h.1,pre.2.1,h.2.2⟩

open Lean Elab Tactic in
local elab "atom_rows" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``Fixed).getPrefix ++ `Keep) (fun m => m.assumption) g
  replaceMainGoal []

set_option maxHeartbeats 2500000 in
theorem callables : Keeps (Fixed b u) Check.declareCallables := by
  unfold Check.declareCallables
  atom_rows

open BodyLimits.Declaration (Key)

private theorem sameItem {xs : List α} {keys : α → List Key} {x y : α} {k : Key}
    (nd : (xs.flatMap keys).Nodup) (left : x ∈ xs) (right : y ∈ xs)
    (a : k ∈ keys x) (b : k ∈ keys y) : x = y := by
  have disjoint := (List.pairwise_flatMap.mp nd).2
  let rel := fun i j => k ∈ keys i → k ∈ keys j → i = j
  have forward : xs.Pairwise rel :=
    disjoint.imp fun apart ma mb => (apart _ ma _ mb rfl).elim
  have reverse : xs.Pairwise (flip rel) :=
    disjoint.imp fun apart mb ma => (apart _ ma _ mb rfl).elim
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl) forward reverse left right a b

def Unique (b : St) :=
  ((List.range b.units.size).flatMap (Pass.ownerKeys b.units)).Nodup

theorem Origin.only {key item} (src : Origin b.units key) (nd : Unique b)
    (lt : u ∈ List.range b.units.size) (mem : item ∈ b.units[u]!.file.items)
    (same : Key.typeName key ∈ Pass.itemKeys b.units[u]!.pre item) :
    ∃ x : TypeItem, item = .type x ∧ x.def_ = .atoms := by
  obtain ⟨v,ok,x,decl,atoms,rfl⟩ := src
  have self : Key.typeName (b.units[v]!.pre ++ x.name.text) ∈
      Pass.itemKeys b.units[v]!.pre (.type x) := .head _
  have eq := sameItem (keys := Pass.ownerKeys b.units) nd lt ok
    (List.mem_flatMap.mpr ⟨_,mem,same⟩) (List.mem_flatMap.mpr ⟨_,decl,self⟩)
  subst v
  have localKeys := (List.pairwise_flatMap.mp nd).1 u lt
  exact ⟨x,sameItem localKeys mem decl same self,atoms⟩

/-- A name returned for the current source item cannot point at a
reserved atom row. This also applies to generic struct names. -/
private theorem outside {item key id} (owners : Pass.Owners b) (nd : Unique b)
    (lt : u ∈ List.range b.units.size) (mem : item ∈ b.units[u]!.file.items)
    (notAtom : ∀ x : TypeItem, item = .type x → x.def_ ≠ .atoms)
    (here : Key.typeName key ∈ Pass.itemKeys b.units[u]!.pre item)
    (pre : Fixed b u s) (found : s.names.get? key = some (.def_ id)) :
    ¬ Row b.units b id := by
  rintro ⟨name,labels,slot,origin⟩
  rw [pre.2.2.1] at found
  have own := owners.named _ _ found
  rw [slot] at own
  obtain rfl : name = key := Option.some.inj own
  obtain ⟨x,eq,atoms⟩ := origin.only (b := b) nd lt mem here
  exact notAtom x eq atoms

theorem replaceOther {id kind}
    (apart : ¬ Row b.units b id) : Keeps (Fixed b u) (Check.setKind id kind) := by
  intro s pre v t run
  cases run
  refine ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2.1,?_⟩
  intro i row
  have ne : id ≠ i := by rintro rfl; exact apart row
  rw [Array.getElem?_modify,ite_eq_right ne]
  exact pre.2.2.2.2 i row

set_option maxHeartbeats 2000000 in
theorem defined (owners : Pass.Owners b) (nd : Unique b)
    (run : Check.defineTypes.run b = .ok ((),t)) : Fixed b b.cur t := by
  unfold Check.defineTypes at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  clear run
  refine forMembers (P := Fixed b b.cur) loop (.start _) ?_
  intro u lt _ a _ _ pre step
  obtain ⟨⟨⟩,_,body,done⟩ := bindRun step
  cases done
  obtain ⟨endState,inside,rfl⟩ := Pass.inUnitEffect body
  obtain ⟨_,_,read,inside⟩ := bindRun inside
  cases read
  obtain ⟨⟨⟩,_,items,last⟩ := bindRun inside
  cases last
  suffices Fixed b u endState from ⟨this.1,pre.2.1,this.2.2⟩
  refine forMembers (P := Fixed b u) items ⟨pre.1,rfl,pre.2.2⟩ ?_
  intro item mem _ s _ z h one
  change item ∈ a.units[u]!.file.items at mem
  rw [pre.1] at mem
  have same : s.units[s.cur]!.pre = b.units[u]!.pre := by rw [h.1,h.2.1]
  clear loop body step items
  cases item <;> dsimp only at one <;> try (cases one; exact h)
  case struct x =>
    obtain ⟨_,_,read,rest⟩ := bindRun one
    cases read
    obtain ⟨_,_,name,rest⟩ := bindRun rest
    cases name
    split at rest
    · rename_i id hit
      have apart := outside owners nd lt mem (by intros; contradiction)
        (by rw [same]; exact .head _) h hit
      obtain ⟨fs,_,fields,rest⟩ := bindRun rest
      obtain ⟨⟨⟩,_,write,rest⟩ := bindRun rest
      have mid := replaceOther apart (Keep.fields h fields) write
      exact (show Keeps (Fixed b u) _ from by atom_rows) mid rest
    · cases rest; exact h
  case type x =>
    split at one
    · cases one; exact h
    split at one
    · rename_i ds form
      obtain ⟨_,_,read,rest⟩ := bindRun one
      cases read
      obtain ⟨_,_,name,rest⟩ := bindRun rest
      cases name
      split at rest
      · rename_i id hit
        have apart := outside owners nd lt mem (by rintro y eq; cases eq; rw [form]; simp)
          (by rw [same]; exact .head _) h hit
        obtain ⟨cs,_,ctors,rest⟩ := bindRun rest
        obtain ⟨⟨⟩,_,write,last⟩ := bindRun rest
        cases last
        apply replaceOther apart _ write
        exact (show Keeps (Fixed b u) _ from by atom_rows) h ctors
      · cases rest; exact h
    · exact (show Keeps (Fixed b u) _ from by atom_rows) h one
    · cases one; exact h

open BodyLayout.ConstantRows (Visit checkType checkValue)

variable {st : St} {rs : BodyLimits.RequestRoots st}

theorem headers (selected : BodyLimits.roots st = .ok rs)
    (run : BodyLayout.ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),t)) :
    Registered st.units t := by
  unfold BodyLayout.ConstantRows.headers at run
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun run
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨⟨⟩,f,derived,specs⟩ := bindRun h
  have owners := Pass.declaredOwners (by
    exact ⟨rfl,by intro k i hit; simp [BodyEntry.recordingStart] at hit⟩) types
  have pre := (Pass.installConstants consts).2.2.2.2.trans (Pass.Safe.checkGivens.tables givens)
  have init : Registered st.units a := registered (s := BodyEntry.recordingStart st) rfl types
  have before : Registered st.units c := init.later pre (by
    rw [(Log.Safe.checkGivens.run givens).atoms,(BodyLayout.ConstantRows.install consts).1])
  have names : Pass.Owners c := by
    refine ⟨pre.globals.trans owners.empty,?_⟩
    intro k id hit
    rw [pre.names] at hit
    obtain ⟨r,slot,eq⟩ := Option.map_eq_some_iff.mp (owners.named _ _ hit)
    exact Option.map_eq_some_iff.mpr ⟨r,pre.slot slot,eq⟩
  have unique : Unique c := by
    unfold Unique
    rw [before.units]
    exact Pass.ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)
  have ready : Registered st.units d := by
    rw [← before.units]
    exact (defined names unique defs).registered (by rw [before.units]; exact before)
  have after : Registered st.units e := by
    rw [← ready.units]
    exact (callables (.start d) calls).registered (by rw [ready.units]; exact ready)
  have derivedRows : Keeps (Fixed e e.cur) Check.declareDerived := by
    unfold Check.declareDerived
    atom_rows
  have final := (Pass.Safe.declareDerived.tables derived).trans (Pass.Safe.declareSpecs.tables specs)
  exact after.later final ((Log.Safe.declareSpecs.run specs).atoms.trans
    (derivedRows (.start e) derived).2.2.2.1)

theorem visitHistory {f keys z}
    (safe : ∀ a k, Log.Safe (f a k))
    (visits : BodyLayout.ConstantRows.Visits f b keys z) : Log.Progress true b z := by
  induction visits with
  | nil => exact .refl _
  | cons one _ ih => exact ((safe _ _).run one).trans ih

theorem safeValue (a k) : Log.Safe (BodyLayout.ConstantRows.checkValue a k) := by
  unfold BodyLayout.ConstantRows.checkValue
  check_log

/-- The atom table is read at the assignment, before the final
recording. Its allocated row survives every subsequent type extension. -/
theorem layout {g m} {h : History g m st} {ph : Phases h} {key item e name entries id i}
    (v : Visit st ph.declared key item e) (selected : BodyLimits.roots st = .ok rs)
    (hit : v.before.atoms.get? name = some entries) (mem : (id,i) ∈ entries) :
    Front.lay st Front.layDepth (.def_ id) = some .atom := by
  have types := visitHistory (by intros; unfold checkType; check_log) v.types
  have prior := visitHistory safeValue v.prefixChecks
  rw [prior.atoms,types.atoms] at hit
  obtain ⟨name,labels,slot,_⟩ := (headers selected v.setup).rows hit mem
  have before := (v.types.progress BodyLayout.ConstantRows.typeSafe).during.toTables.trans
    (v.prefixChecks.progress BodyLayout.ConstantRows.valueSafe).during.toTables
  have entered : Pass.Tables v.start (BodyLayout.ConstantRows.entering v.before item) :=
    before.trans (.same rfl rfl rfl rfl rfl rfl rfl)
  have after := ((Pass.Safe.expr _ _).tables v.run).trans v.later.toTables
  have row := (entered.trans after).slot slot
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay]
  simp only [Pass.noOpaque h,List.contains_nil,Bool.false_eq_true,↓reduceIte,row]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.AtomRows
