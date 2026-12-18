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

/-- The selection key covers generic declarations too. A different
item cannot install a concrete type under a generic struct's name. -/
theorem soleOwner {v : Nat} {i : _root_.Surface.Item}
    (distinct : BodyLimits.Declaration.Distinct s)
    (lt : u ∈ List.range s.units.size) (src : _root_.Surface.Item.struct x ∈ s.units[u]!.file.items)
    (inRange : v ∈ List.range s.units.size) (other : i ∈ s.units[v]!.file.items)
    (hit : Key.typeName (s.units[u]!.pre ++ x.name.text) ∈ Pass.itemKeys s.units[v]!.pre i) :
    v = u ∧ i = .struct x := by
  have self : Key.typeName (s.units[u]!.pre ++ x.name.text) ∈
      Pass.itemKeys s.units[u]!.pre (.struct x) := .head _
  obtain ⟨rfl,localKeys⟩ := singleSource (Pass.ownerKeysUnique distinct) inRange lt
    (List.mem_flatMap.mpr ⟨_,other,hit⟩) (List.mem_flatMap.mpr ⟨_,src,self⟩)
  exact ⟨rfl,(singleSource localKeys other src hit self).1⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterOwner
