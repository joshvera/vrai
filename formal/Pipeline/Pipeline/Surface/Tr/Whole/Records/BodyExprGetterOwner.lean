import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdinary
import Pipeline.Surface.Tr.Whole.Records.CheckerTypeKeys
import Pipeline.Surface.Tr.Whole.Records.BodyStmtHeaders
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFields

/-! F0012, #440. Connect a derived field to its own ordinary
header before comparing the signature with the receiver. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterOwner
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory

variable {s t : St} {u : Nat} {x : _root_.Surface.StructItem} {f : _root_.Surface.FnItem}

private theorem keepHeader {xs : List _root_.Surface.Item} {init out : List BodyHistory.Header} {h : BodyHistory.Header}
    {step : _root_.Surface.Item → List BodyHistory.Header → M (ForInStep (List BodyHistory.Header))}
    (run : (forIn xs init step).run s = .ok (out,t))
    (one : ∀ i a b z, (step i a).run s = .ok (b,z) →
      z = s ∧ ∃ next, b = .yield next ∧ (h ∈ a ∨ i = .struct x → h ∈ next))
    (mem : h ∈ init ∨ _root_.Surface.Item.struct x ∈ xs) : h ∈ out := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil] at run; cases run; simpa using mem
  | cons i xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨rfl,next,rfl,keep⟩ := one _ _ _ _ first
    apply ih rest
    rw [List.mem_cons] at mem
    rcases mem with old | eq | later
    · exact .inl (keep (.inl old))
    · exact .inl (keep (.inr eq.symm))
    · exact .inr later

/-- Recover the full header, including its owner and absence of a trait,
without decomposing a concatenated key. -/
theorem header (lt : u ∈ List.range s.units.size)
    (src : _root_.Surface.Item.struct x ∈ s.units[u]!.file.items)
    (plain : x.typeParams.isEmpty = true) (field : f ∈ x.derived) :
    Pass.Valid s (u,some x.name,none,f) := by
  refine ⟨lt,?_⟩
  have run := Pass.itemsRun {s with cur := u}
  unfold Check.fnItems at run
  obtain ⟨_,_,read,h⟩ := bindRun run
  cases read
  obtain ⟨_,_,loop,last⟩ := bindRun h
  cases last
  refine keepHeader (x := x) loop ?_ (.inr src)
  intro i a b z one
  cases i <;> dsimp only at one
  case impl i =>
    obtain ⟨flag,_,check,part⟩ := bindRun one
    cases BodyStmt.Sites.monoRead check
    cases flag <;> cases part
    · exact ⟨rfl,_,rfl,fun h => List.mem_append_left _ (by simpa using h)⟩
    · exact ⟨rfl,_,rfl,by simp⟩
  case struct r =>
    split at one <;> cases one
    · refine ⟨rfl,_,rfl,?_⟩
      rintro (old | eq)
      · exact List.mem_append_left _ old
      · cases eq; exact List.mem_append_right _ (List.mem_map.mpr ⟨_,field,rfl⟩)
    · refine ⟨rfl,_,rfl,?_⟩
      rintro (old | eq)
      · exact old
      · cases eq; contradiction
  case fn => cases one; exact ⟨rfl,_,rfl,fun h => List.mem_append_left _ (by simpa using h)⟩
  all_goals cases one; exact ⟨rfl,_,rfl,by simp⟩

theorem headerKey (s : St) (u : Nat) (x : _root_.Surface.StructItem) (f : _root_.Surface.FnItem) :
    Pass.key s u (some x.name,none,f) = s!"{s.units[u]!.pre ++ x.name.text}::{f.name.text}" := by
  change s.units[u]!.pre ++ s!"{x.name.text}::{f.name.text}" = _
  change s.units[u]!.pre ++ (x.name.text ++ "::" ++ f.name.text) =
    (s.units[u]!.pre ++ x.name.text) ++ "::" ++ f.name.text
  simp only [String.append_assoc]

open BodyLimits.Declaration (Key)

private theorem singleSource {α : Type} {xs : List α} {keys : α → List Key}
    {a b : α} {k : Key} (unique : (xs.flatMap keys).Nodup)
    (ma : a ∈ xs) (mb : b ∈ xs) (ha : k ∈ keys a) (hb : k ∈ keys b) :
    a = b ∧ (keys a).Nodup := by
  induction xs with
  | nil => cases ma
  | cons i xs ih =>
    rw [List.flatMap_cons] at unique
    obtain ⟨first,rest,apart⟩ := List.nodup_append.mp unique
    rcases List.mem_cons.mp ma with rfl | tailA <;>
      rcases List.mem_cons.mp mb with rfl | tailB
    · exact ⟨rfl,first⟩
    · exact (apart _ ha _ (List.mem_flatMap.mpr ⟨_,tailB,hb⟩) rfl).elim
    · exact (apart _ hb _ (List.mem_flatMap.mpr ⟨_,tailA,ha⟩) rfl).elim
    · exact ih rest tailA tailB

/-- The declaration key identifies a single source item even when
the competing items occur in different units. -/
theorem sameItem {v : Nat} {i j : _root_.Surface.Item} {k : Key}
    (distinct : BodyLimits.Declaration.Distinct s)
    (lt : u ∈ List.range s.units.size) (src : j ∈ s.units[u]!.file.items)
    (inRange : v ∈ List.range s.units.size) (other : i ∈ s.units[v]!.file.items)
    (self : k ∈ Pass.itemKeys s.units[u]!.pre j)
    (hit : k ∈ Pass.itemKeys s.units[v]!.pre i) : v = u ∧ i = j := by
  obtain ⟨rfl,localKeys⟩ := singleSource (Pass.ownerKeysUnique distinct) inRange lt
    (List.mem_flatMap.mpr ⟨_,other,hit⟩) (List.mem_flatMap.mpr ⟨_,src,self⟩)
  exact ⟨rfl,(singleSource localKeys other src hit self).1⟩

/-- The selection key covers generic declarations too. A different
item cannot install a concrete type under a generic struct's name. -/
theorem soleOwner {v : Nat} {i : _root_.Surface.Item}
    (distinct : BodyLimits.Declaration.Distinct s)
    (lt : u ∈ List.range s.units.size) (src : _root_.Surface.Item.struct x ∈ s.units[u]!.file.items)
    (inRange : v ∈ List.range s.units.size) (other : i ∈ s.units[v]!.file.items)
    (hit : Key.typeName (s.units[u]!.pre ++ x.name.text) ∈ Pass.itemKeys s.units[v]!.pre i) :
    v = u ∧ i = .struct x := by
  exact sameItem distinct lt src inRange other (.head _) hit

open BodyStmt.Log (forMembers)

private structure Vacant (key : String) (initial current : St) : Prop where
  units : current.units = initial.units
  cur : current.cur = initial.cur
  empty : current.names.get? key = none

variable {z : St} {key : String}

private theorem Vacant.after {α} {p : M α} {a}
    (before : Vacant key s t) (safe : Pass.Safe p) (run : p.run t = .ok (a,z)) :
    Vacant key s z :=
  ⟨(safe.tables run).units.trans before.units,
    (safe.progress (b := true) run).cur.trans before.cur,by
      rw [(safe.tables run).names]; exact before.empty⟩

private theorem Vacant.insert {name : _root_.Surface.Ident} {kind}
    (before : Vacant key s t) (apart : s.units[s.cur]!.pre ++ name.text ≠ key)
    (run : (Check.declareTypeName name kind).run t = .ok ((),z)) :
    Vacant key s z := by
  unfold Check.declareTypeName at run
  split at run
  · contradiction
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  split at run
  · contradiction
  cases run
  refine ⟨before.units,before.cur,?_⟩
  rw [Std.HashMap.get?_insert,before.units,before.cur]
  split
  · rename_i eq; exact (apart (eq_of_beq eq)).elim
  · exact before.empty

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- A generic struct cannot borrow a nominal row from another item.
The type pass only updates the generic registry at its own item. -/
theorem genericVacant {st : St}
    (distinct : BodyLimits.Declaration.Distinct st)
    (lt : u ∈ List.range st.units.size) (src : _root_.Surface.Item.struct x ∈ st.units[u]!.file.items)
    (generic : x.typeParams.isEmpty = false)
    (units : s.units = st.units) (empty : s.names.get? (st.units[u]!.pre ++ x.name.text) = none)
    (run : Check.declareTypes.run s = .ok ((),t)) :
    t.names.get? (st.units[u]!.pre ++ x.name.text) = none := by
  let k := st.units[u]!.pre ++ x.name.text
  unfold Check.declareTypes at run
  obtain ⟨_,_,read,next⟩ := bindRun run
  cases read
  obtain ⟨_,a,model,next⟩ := bindRun next
  have start : Vacant k s a := by
    refine forMembers (P := Vacant k s) model ⟨rfl,rfl,empty⟩ ?_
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
  suffices Vacant k s t from this.empty
  refine forMembers (P := Vacant k s) loop start ?_
  intro v inRange _ b _ _ prev step
  rw [start.units,units] at inRange
  obtain ⟨_,_,inside,done⟩ := bindRun step
  cases done
  obtain ⟨endState,body,rfl⟩ := Pass.inUnitEffect inside
  obtain ⟨_,_,read,items⟩ := bindRun body
  cases read
  obtain ⟨_,_,loopItems,last⟩ := bindRun items
  cases last
  let entry := {b with cur := v}
  suffices Vacant k entry endState from
    ⟨this.units.trans prev.units,prev.cur,this.empty⟩
  refine forMembers (P := Vacant k entry) loopItems ⟨rfl,rfl,prev.empty⟩ ?_
  intro i mem _ c _ _ before one
  have equal : entry.units = st.units := prev.units.trans units
  change i ∈ entry.units[v]!.file.items at mem
  rw [equal] at mem
  have only : Key.typeName k ∈ Pass.itemKeys entry.units[entry.cur]!.pre i →
      i = .struct x := by
    rw [equal]
    exact fun hit => (soleOwner distinct lt src inRange mem hit).2
  cases i <;> dsimp only at one <;> try (cases one; exact before)
  case struct y =>
    split at one
    · obtain ⟨_,_,check,tail⟩ := bindRun one
      have after := before.after (Pass.Safe.declareGeneric _ _) check
      cases tail; exact ⟨after.units,after.cur,after.empty⟩
    rename_i plain
    have apart : entry.units[entry.cur]!.pre ++ y.name.text ≠ k := by
      intro eq
      cases only (by simp [Pass.itemKeys,eq])
      simp [generic] at plain
    obtain ⟨_,_,read,tail⟩ := bindRun one
    cases read
    obtain ⟨_,_,push,tail⟩ := bindRun tail
    obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
    cases last
    exact (before.after (Pass.Safe.pushType _) push).insert apart put
  case type y =>
    have apart : entry.units[entry.cur]!.pre ++ y.name.text ≠ k := by
      intro eq
      cases only (by simp [Pass.itemKeys,eq])
    split at one
    · obtain ⟨_,_,check,tail⟩ := bindRun one
      have after := before.after (Pass.Safe.declareGeneric _ _) check
      cases tail; exact ⟨after.units,after.cur,after.empty⟩
    cases form : y.def_ <;> rw [form] at one <;> dsimp only at one
    case alias =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
      cases last
      exact before.insert apart put
    case variant =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      obtain ⟨_,_,push,tail⟩ := bindRun tail
      obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
      cases last
      exact (before.after (Pass.Safe.pushType _) push).insert apart put
    case atoms =>
      obtain ⟨_,_,read,tail⟩ := bindRun one
      cases read
      split at tail
      · obtain ⟨⟨_,_⟩,_,given,tail⟩ := bindRun tail
        obtain ⟨⟨⟩,_,put,last⟩ := bindRun tail
        cases last
        exact (before.after (Pass.Safe.givenType _) given).insert apart put
      split at tail
      · obtain ⟨_,_,read,tail⟩ := bindRun tail
        cases read
        obtain ⟨_,_,push,tail⟩ := bindRun tail
        obtain ⟨⟨⟩,_,put,tail⟩ := bindRun tail
        obtain ⟨_,_,atoms,last⟩ := bindRun tail
        cases last
        refine forMembers (P := Vacant k entry) atoms
          ((before.after (Pass.Safe.pushType _) push).insert apart put) ?_
        rintro ⟨_,_⟩ _ _ _ _ _ h action
        cases action; exact ⟨h.units,h.cur,h.empty⟩
      · obtain ⟨_,_,_,tail⟩ := bindRun tail
        obtain ⟨_,_,_,tail⟩ := bindRun tail
        split at tail <;> contradiction

/-- The owner lookup used by a getter excludes the generic branch of
the header filter, even if field definitions allocated instances. -/
theorem concrete {g model rs id}
    (history : BodyHistory.History g model s) (selected : BodyLimits.roots s = .ok rs)
    (lt : u ∈ List.range s.units.size) (src : _root_.Surface.Item.struct x ∈ s.units[u]!.file.items)
    (hit : s.names.get? (s.units[u]!.pre ++ x.name.text) = some (.def_ id)) :
    x.typeParams.isEmpty = true := by
  cases generic : x.typeParams.isEmpty with
  | true => rfl
  | false =>
    obtain ⟨ph⟩ := phases history
    have setup := ph.setup
    rw [recordingStartOfStable (w := history) (resolvedInputStability history)] at setup
    unfold declarations at setup
    obtain ⟨⟨⟩,_,types,h⟩ := bindRun setup
    obtain ⟨⟨⟩,_,consts,h⟩ := bindRun h
    obtain ⟨_,_,givens,h⟩ := bindRun h
    obtain ⟨⟨⟩,_,defs,h⟩ := bindRun h
    obtain ⟨⟨⟩,_,calls,h⟩ := bindRun h
    obtain ⟨_,_,derived,h⟩ := bindRun h
    obtain ⟨_,_,specs,finish⟩ := bindRun h
    have empty := genericVacant (s := BodyEntry.recordingStart s)
      (BodyLimits.roots_distinctDeclarations selected)
      lt src generic rfl (by simp [BodyEntry.recordingStart]) types
    have before := (Pass.installConstants consts).2.2.2.2.trans
      (Pass.Safe.checkGivens.tables givens)
    have same := (BodyRecords.definedNames (n := 0)
      ⟨Nat.zero_le _,fun _ _ _ lt => absurd lt (Nat.not_lt_zero _)⟩ defs).2
    have after := (Pass.declare calls).tables.trans ((Pass.Safe.declareDerived.tables derived).trans
      ((Pass.Safe.declareSpecs.tables specs).trans ((Pass.Safe.defineConsts.tables finish).trans
      (Pass.intervals ph).total.toTables)))
    rw [after.names,same,before.names,empty] at hit
    contradiction

/-- The owner and the function come from the same declaration. -/
def Owns (st : St) (id : Nat) (field key : String) : Prop :=
  ∃ (u : Nat) (name : _root_.Surface.Ident) (f : _root_.Surface.FnItem),
    Pass.Valid st (u,some name,none,f) ∧
    st.names.get? (st.units[u]!.pre ++ name.text) = some (.def_ id) ∧
    f.name.text = field ∧ Pass.key st u (some name,none,f) = key

private structure Tracked (st : St) (unit : Nat) (a : St) : Prop where
  units : a.units = st.units
  names : a.names = st.names
  cur : a.cur = unit
  rows : ∀ id field key ty, (id,field,key,ty) ∈ a.derived → Owns st id field key

private theorem Tracked.append {st a : St} {id field ty}
    (pre : Tracked st u a) (owned : Owns st id field key) :
    Tracked st u {a with derived := a.derived ++ [(id,field,key,ty)]} := by
  refine ⟨pre.units,pre.names,pre.cur,?_⟩
  intro i n k y mem
  rcases List.mem_append.mp mem with old | last
  · exact pre.rows _ _ _ _ old
  · cases List.mem_singleton.mp last; exact owned

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem track {g model st rs}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (start : Tracked st u s) (run : Check.declareDerived.run s = .ok ((),t)) :
    Tracked st u t := by
  unfold Check.declareDerived at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  refine forMembers (P := Tracked st u) loop start ?_
  intro v lt _ a _ _ prior ok
  rw [start.units] at lt
  obtain ⟨⟨⟩,_,inside,done⟩ := bindRun ok
  cases done
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect inside
  obtain ⟨_,_,unit,afterUnit⟩ := bindRun body
  cases unit
  obtain ⟨_,_,items,done⟩ := bindRun afterUnit
  cases done
  suffices Tracked st v z from ⟨this.units,this.names,prior.cur,this.rows⟩
  refine forMembers (P := Tracked st v) items ⟨prior.units,prior.names,rfl,prior.rows⟩ ?_
  intro i src _ b _ _ old one
  change i ∈ a.units[v]!.file.items at src
  rw [prior.units] at src
  cases i <;> dsimp only at one <;> try (cases one; exact old)
  case struct x =>
    split at one
    · cases one; exact old
    obtain ⟨_,_,get,rest⟩ := bindRun one
    cases get
    obtain ⟨_,_,qual,rest⟩ := bindRun rest
    cases qual
    split at rest
    · rename_i id hit
      change b.names.get? (b.units[b.cur]!.pre ++ x.name.text) = some (.def_ id) at hit
      rw [old.names,old.units,old.cur] at hit
      have plain := concrete history selected lt src hit
      obtain ⟨_,_,ds,done⟩ := bindRun rest
      cases done
      refine forMembers (P := Tracked st v) ds old ?_
      intro d field _ c _ _ pre entry
      split at entry
      · contradiction
      obtain ⟨_,_,readKey,next⟩ := bindRun entry
      cases readKey
      obtain ⟨_,_,read,rest⟩ := bindRun next
      cases read
      split at rest
      · obtain ⟨_,_,put,last⟩ := bindRun rest
        cases put; cases last
        apply pre.append
        refine ⟨v,x.name,d,header lt src plain field,hit,rfl,?_⟩
        rw [headerKey]
        change (st.units[v]!.pre ++ x.name.text) ++ "::" ++ d.name.text =
          c.units[c.cur]!.pre ++ (x.name.text ++ "::" ++ d.name.text)
        simp only [pre.units,pre.cur,String.append_assoc]
      · contradiction
    · cases rest; exact old

/-- Trace every selected getter row back to the ordinary registration
slot for its own struct, including its unit and full owner identifier. -/
theorem registered {g model rs id field ty}
    (history : BodyHistory.History g model s) (selected : BodyLimits.roots s = .ok rs)
    (mem : (id,field,key,ty) ∈ s.derived) : Owns s id field key := by
  obtain ⟨ph⟩ := phases history
  have setup := ph.setup
  rw [recordingStartOfStable (w := history) (resolvedInputStability history)] at setup
  unfold declarations at setup
  obtain ⟨⟨⟩,_,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,_,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,a,calls,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,derived,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,specs,finish⟩ := bindRun h
  have after := (Pass.Safe.declareDerived.tables derived).trans
    ((Pass.Safe.declareSpecs.tables specs).trans ((Pass.Safe.defineConsts.tables finish).trans
    (Pass.intervals ph).total.toTables))
  open BodyStmt.Log in
    have empty : a.derived = [] :=
      (BodyStmt.Log.Safe.declareCallables (BodyEntry.recordingStart s)
        (BodyStmt.Log.Safe.defineTypes false _ (BodyStmt.Log.Safe.checkGivens false _
          (BodyStmt.Log.Safe.declareConsts false _ (BodyStmt.Log.Safe.declareTypes _
            (.refl _) types) consts) givens) defs) calls).derived
    have post := ((BodyStmt.Log.Safe.declareSpecs.run specs).trans
      (BodyStmt.Log.Safe.defineConsts.run finish)).toHistory.trans
        ((sequence ph).history history.completed)
    rw [post.derived] at mem
    have start : Tracked s a.cur a := ⟨after.units.symm,after.names.symm,rfl,by simp [empty]⟩
    exact (track history selected start derived).rows _ _ _ _ mem

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterOwner
