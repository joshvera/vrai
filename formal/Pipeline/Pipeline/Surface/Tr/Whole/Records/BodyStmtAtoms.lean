import Pipeline.Surface.Tr.Whole.Records.BodyStmtPaths
import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot
import Pipeline.Surface.Tr.Whole.Records.CheckerRegistry

/-! F0019, #440. Atom entries come from the model's atom declarations.
The declaration key identifies the row even for a label shared by
several types or a name containing a namespace separator. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.AtomRows
open _root_.Surface
open _root_.Surface.Check (St M SrcUnit)
open BodyHistory
open Log (forMembers)

variable {s t : St} {us : Array SrcUnit} {u id : Nat} {name : String}

def Origin (us : Array SrcUnit) (name : String) : Prop :=
  ∃ u ∈ List.range us.size, ∃ x : TypeItem, _root_.Surface.Item.type x ∈ us[u]!.file.items ∧
    x.def_ = .atoms ∧ name = us[u]!.pre ++ x.name.text

def Row (us : Array SrcUnit) (s : St) (id : Nat) : Prop :=
  ∃ name labels, s.types[id]? = some ⟨name,.atoms labels⟩ ∧ Origin us name

structure Registered (us : Array SrcUnit) (s : St) : Prop where
  units : s.units = us
  rows : ∀ {key entries id i}, s.atoms.get? key = some entries →
    (id,i) ∈ entries → Row us s id

theorem Row.later (r : Row us s id) (tables : Pass.Tables s t) : Row us t id := by
  obtain ⟨name,labels,slot,src⟩ := r
  exact ⟨name,labels,tables.slot slot,src⟩

theorem Registered.later (r : Registered us s) (tables : Pass.Tables s t)
    (atoms : t.atoms = s.atoms) : Registered us t := by
  refine ⟨tables.units.trans r.units,?_⟩
  rw [atoms]
  exact fun hit mem => (r.rows hit mem).later tables

private structure Here (us : Array SrcUnit) (u : Nat) (s : St) : Prop extends Registered us s where
  cur : s.cur = u

private theorem Here.after {α} {f : M α} {a} (h : Here us u s)
    (safe : Pass.Safe f) (keep : Log.Safe f) (run : f.run s = .ok (a,t)) : Here us u t :=
  ⟨h.later (safe.tables run) (keep.run run).atoms,
    (safe.progress (b := true) run).cur.trans h.cur⟩

private theorem Here.named {x ty} (h : Here us u s)
    (run : (Check.declareTypeName x ty).run s = .ok ((),t)) :
    Here us u t ∧ t.types = s.types := by
  unfold Check.declareTypeName at run
  split at run
  · contradiction
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  split at run
  · contradiction
  cases run
  exact ⟨⟨⟨h.units,h.rows⟩,h.cur⟩,rfl⟩

private theorem addLabel (h : Here us u s) (row : Row us s id) (key : String) (j : Nat) :
    let t := {s with atoms := s.atoms.insert key (s.atoms.getD key [] ++ [(id,j)])}
    Here us u t ∧ Row us t id := by
  refine ⟨⟨⟨h.units,?_⟩,h.cur⟩,row⟩
  intro k entries a i hit mem
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · cases hit
    rcases List.mem_append.mp mem with old | new
    · rw [Std.HashMap.getD_eq_getD_getElem?,← Std.HashMap.get?_eq_getElem?] at old
      cases eq : s.atoms.get? key with
      | none => rw [eq] at old; cases old
      | some xs => rw [eq] at old; exact h.rows eq old
    · cases List.mem_singleton.mp new; exact row
  · exact h.rows hit mem

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- Keep the declaring item and unit at the allocation site. A
repeated label appends an owner without discarding earlier owners. -/
theorem registered (empty : s.atoms = {}) (run : Check.declareTypes.run s = .ok ((),t)) :
    Registered s.units t := by
  unfold Check.declareTypes at run
  obtain ⟨_,_,read,next⟩ := bindRun run
  cases read
  obtain ⟨_,a,given,next⟩ := bindRun next
  have start : Registered s.units a := by
    refine forMembers (P := Registered s.units) given ⟨rfl,?_⟩ ?_
    · intro key entries _ _ hit
      rw [empty] at hit
      simp at hit
    intro e _ _ _ _ _ h step
    dsimp only at step
    split at step
    · split at step
      · contradiction
      · cases step; exact h
    · cases step; exact h
  obtain ⟨_,_,read,next⟩ := bindRun next
  cases read
  obtain ⟨_,_,loop,last⟩ := bindRun next
  dsimp only at last
  split at last
  · contradiction
  cases last
  clear run
  refine forMembers (P := Registered s.units) loop start ?_
  intro u withinRange _ b _ _ pre step
  rw [start.units] at withinRange
  obtain ⟨_,_,inside,done⟩ := bindRun step
  cases done
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect inside
  obtain ⟨_,_,unit,body⟩ := bindRun body
  cases unit
  obtain ⟨_,_,items,last⟩ := bindRun body
  cases last
  suffices Here s.units u z from ⟨this.units,this.rows⟩
  refine forMembers (P := Here s.units u) items ⟨⟨pre.units,pre.rows⟩,rfl⟩ ?_
  intro item mem _ c _ _ h one
  change item ∈ b.units[u]!.file.items at mem
  rw [pre.units] at mem
  cases item <;> dsimp only at one <;> try (cases one; exact h)
  case struct x =>
    split at one
    · obtain ⟨_,_,check,tail⟩ := bindRun one
      have after := h.after (Pass.Safe.declareGeneric _ _) (Log.Safe.declareGeneric _ _) check
      cases tail; exact ⟨⟨after.units,after.rows⟩,after.cur⟩
    obtain ⟨_,_,read,tail⟩ := bindRun one
    cases read
    obtain ⟨_,_,push,tail⟩ := bindRun tail
    obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
    cases last
    exact ((h.after (Pass.Safe.pushType _) (Log.Safe.pushType _) push).named put).1
  case type x =>
    split at one
    · obtain ⟨_,_,check,tail⟩ := bindRun one
      have after := h.after (Pass.Safe.declareGeneric _ _) (Log.Safe.declareGeneric _ _) check
      cases tail; exact ⟨⟨after.units,after.rows⟩,after.cur⟩
    cases kind : x.def_ <;> rw [kind] at one <;> dsimp only at one
    case alias =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
      cases last
      exact (h.named put).1
    case variant =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      obtain ⟨_,_,push,tail⟩ := bindRun tail
      obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
      cases last
      exact ((h.after (Pass.Safe.pushType _) (Log.Safe.pushType _) push).named put).1
    case atoms =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      split at tail
      · obtain ⟨⟨_,_⟩,_,given,tail⟩ := bindRun tail
        obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
        cases last
        exact ((h.after (Pass.Safe.givenType _) (Log.Safe.givenType _) given).named put).1
      split at tail
      · obtain ⟨_,_,read,tail⟩ := bindRun tail
        cases read
        obtain ⟨id,_,push,tail⟩ := bindRun tail
        obtain ⟨⟨⟩,y,put,tail⟩ := bindRun tail
        obtain ⟨_,_,atoms,last⟩ := bindRun tail
        cases last
        obtain ⟨start,rows⟩ := (h.after (Pass.Safe.pushType _) (Log.Safe.pushType _) push).named put
        have row : Row s.units y id := by
          cases push
          unfold Row
          rw [rows,Array.getElem?_push_size]
          refine ⟨_,_,rfl,u,withinRange,x,mem,kind,?_⟩
          rw [h.units,h.cur]
        refine (forMembers (P := fun a => Here s.units u a ∧ Row s.units a id)
          atoms ⟨start,row⟩ ?_).1
        rintro ⟨label,i⟩ _ _ _ _ _ ⟨prev,slot⟩ step
        cases step
        exact addLabel prev slot label.text i
      · obtain ⟨_,_,_,tail⟩ := bindRun tail
        obtain ⟨_,_,_,tail⟩ := bindRun tail
        split at tail <;> contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.AtomRows
