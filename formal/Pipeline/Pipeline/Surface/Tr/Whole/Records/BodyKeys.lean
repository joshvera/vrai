import Surface.Check.Model
import Std.Data.HashMap.Lemmas

/-! # Keys other than spans in the checked body frame (F0019, #440) -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface

/-- On a safe fold the recorded literal already denotes the adjusted
endpoint. At the minimum integer we keep the pending adjustment. -/
theorem literal_endpoint (n : Int) (sp : Span) (u : Nat) (dec : Bool) :
    ∃ m d, Check.boundPayload (.mk (.int n) sp) u dec = (.mk (.int m) sp, u, d) ∧
      (if d then m - 1 else m) = (if dec then n - 1 else n) := by
  cases dec <;> simp [Check.boundPayload]
  split <;> simp

/-- What each form of sharing requires of the retained payload. A path
is resolved in its original unit, including through import aliases. -/
def BoundAt (s : Check.St) (b : Check.BoundPayload) : Check.BoundId → Prop
  | .literal n => (∃ sp, b.1 = .mk (.int n) sp) ∧ b.2.2 = false
  | .constant home k d =>
    (∃ p n, Check.boundId.barePath checkDepth b.1 = some p ∧
      Check.scopedPath.go s b.2.1 p.segments = (home,[n]) ∧
      k = s.units[home]!.pre ++ n.text ∧ s.consts.contains k = true) ∧ b.2.2 = d
  | .computed code d =>
    Check.BoundSyntax.expr (Check.boundScope s b.2.1) checkDepth b.1 = code ∧ b.2.2 = d

theorem boundAt_id (s : Check.St) (b : Check.BoundPayload) :
    BoundAt s b (Check.boundId s b) := by
  rcases b with ⟨e,u,d⟩
  unfold Check.boundId
  dsimp only
  split
  · exact ⟨⟨_,rfl⟩,rfl⟩
  · split
    · split
      · split
        · exact ⟨⟨_,_,by assumption,by assumption,rfl,by assumption⟩,rfl⟩
        · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

private theorem same_adjustment (s t : Check.St) (a b : Check.BoundPayload)
    (eq : Check.boundId s a = Check.boundId t b) : a.2.2 = b.2.2 := by
  have ha := boundAt_id s a
  have hb := boundAt_id t b
  rw [eq] at ha
  generalize Check.boundId t b = i at ha hb
  cases i <;> simp only [BoundAt] at ha hb <;> exact ha.2.trans hb.2.symm

private theorem boundId_congr (s t : Check.St) (b : Check.BoundPayload)
    (units : s.units = t.units) (consts : s.consts = t.consts)
    (sub : s.tySubst = t.tySubst) (self : s.selfTy? = t.selfTy?) :
    Check.boundId s b = Check.boundId t b := by
  have paths (u : Nat) (xs : List Ident) :
      Check.scopedPath.go s u xs = Check.scopedPath.go t u xs := by
    induction u, xs using Check.scopedPath.go.induct s with
    | case1 u h a tail c hit ih =>
      rw [Check.scopedPath.go.eq_def s, Check.scopedPath.go.eq_def t, ← units]
      simp only [hit, ih]
    | case2 u h a tail miss =>
      rw [Check.scopedPath.go.eq_def s, Check.scopedPath.go.eq_def t, ← units]
      simp only [miss]
    | case3 u r h =>
      rw [Check.scopedPath.go.eq_def s, Check.scopedPath.go.eq_def t]
      split <;> first | rfl | exact False.elim (h _ _ _ rfl)
  simp only [Check.boundId, Check.boundScope, paths, units, consts, sub, self]

/-- A successful write returns a payload with the requested typed
identity and adjustment. Every other payload and display name survives. -/
theorem recordBound_preserves {s t : Check.St} {b : Check.BoundPayload} {name k : String}
    (ok : Check.recordBound s b name = .ok (k,t)) :
    (∃ old, t.boundExprs.get? k = some old ∧
        Check.boundId (t.boundContext k) old = Check.boundId s b ∧
        old.2.2 = b.2.2) ∧
    (∀ j, j ≠ k → t.boundExprs.get? j = s.boundExprs.get? j ∧
        t.boundNames.get? j = s.boundNames.get? j) ∧
    (s.boundExprs.get? k = none → t.boundNames.get? k = some (s.boundInfo name)) := by
  unfold Check.recordBound at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · rename_i old h
    split at ok
    · rename_i id
      cases ok
      have adj := same_adjustment _ _ old b id
      exact ⟨⟨old,h,id,adj⟩, fun _ _ => ⟨rfl,rfl⟩, by rw [h]; simp⟩
    · contradiction
  · cases ok
    refine ⟨⟨b, by simp, ?_, rfl⟩, ?_, ?_⟩
    · simp only [Check.St.boundContext, Std.HashMap.get?_insert, beq_self_eq_true, ↓reduceIte]
      apply boundId_congr <;> rfl
    · intro j hj
      simp [Std.HashMap.getElem?_insert, Ne.symm hj]
    · simp

/-- Both tyDom and the model invariant discard the lower adjustment. -/
theorem recordBound_lower {s t : Check.St} {e : Expr} {u : Nat} {name k : String}
    (ok : Check.recordBound s (Check.boundPayload e u false) name = .ok (k,t)) :
    ∃ expr unit, t.boundExprs.get? k = some (expr, unit, false) := by
  obtain ⟨⟨expr,unit,d⟩, h, _, adj⟩ := (recordBound_preserves ok).1
  have hd : d = false := by simpa [Check.boundPayload] using adj
  exact ⟨expr,unit,hd ▸ h⟩

/-- Successful declaration streams use fresh keys. Inserting a fresh
entry leaves every earlier lookup intact, including those of caches. -/
theorem fresh_preserves {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (k : α) (v : β) (fresh : m.get? k = none)
    (j : α) (x : β) (old : m.get? j = some x) : (m.insert k v).get? j = some x := by
  have ne : k ≠ j := by rintro rfl; rw [fresh] at old; contradiction
  rw [Std.HashMap.get?_insert, ite_eq_right (by simpa using ne), old]

/-- Constructor and atom candidates, generic implementations and call
edges accumulate, retaining all prior entries in their original order. -/
theorem append_preserves {α : Type} (m : Std.HashMap String (List α)) (k : String) (v : α) :
    let t := m.insert k (m.getD k [] ++ [v])
    t.get? k = some (m.getD k [] ++ [v]) ∧ ∀ j, j ≠ k → t.get? j = m.get? j := by
  refine ⟨by simp, ?_⟩
  intro j ne
  simp [Std.HashMap.getElem?_insert, Ne.symm ne]

namespace Declaration

/-- Group related indexes and their type caches under the namespace
which supplies the key. Never infer uniqueness from a map's final keys. -/
inductive Key where
  | typeName (key : String)
  | spec (key : String)
  | const (key : String)
  | callable (key : String)
  | field (id : Nat) (name : String)
  | origin (id : Nat)
  | derived (id : Nat) (name : String)
  | traitBinding (name : String)
  deriving DecidableEq, Repr

private def unitKeys : Check.M (List Key) := do
  let u ← Check.unit
  let mut keys := []
  for i in u.file.items do
    match i with
    | .type t => keys := .typeName (u.pre ++ t.name.text) :: keys
    | .struct s =>
      let k := u.pre ++ s.name.text
      keys := .typeName k :: keys
      if let some (.def_ id) := (← get).names.get? k then
        for f in s.fields do keys := .field id f.name.text :: keys
    | .spec sp => keys := .spec (u.pre ++ sp.name.text) :: keys
    | _ => pure ()
  for (owner, iface, f) in ← Check.fnItems do
    keys := .callable (← Check.callableKey owner f iface) :: keys
  return keys

/-- An instance of an alias reuses its target's type, without a new
monoOrigin entry. Only a new struct or variant allocates an id. -/
private def allocated (st : Check.St) (k : String) : Bool :=
  st.genericStructs.contains k || match st.genericTypes.get? k with
    | some (⟨_,_,.variant _,_⟩,_) => true
    | _ => false

def keys (st : Check.St) : Option (List Key) := do
  let mut ks := st.constOrder.map Key.const ++ st.callableOrder.map Key.callable
  for (id,n,_,_) in st.derived do ks := .derived id n :: ks
  for (n,_) in st.plain do ks := .traitBinding n :: ks
  for ((k,_),t) in st.monoTypes do
    if let .def_ id := t then
      if allocated st k then ks := .origin id :: ks
  for i in List.range st.units.size do
    let .ok (xs,_) := (Check.inUnit i unitKeys).run st | none
    ks := xs ++ ks
  return ks

/-- Use exactly the comparison used by monoTypes.lookup. -/
def check (st : Check.St) : Bool :=
  (keys st).any fun ks => decide ks.Nodup &&
    decide (st.monoTypes.Pairwise fun a b => (a.1 == b.1) = false)

def Distinct (st : Check.St) : Prop :=
  ∃ ks, keys st = some ks ∧ ks.Nodup ∧
    st.monoTypes.Pairwise (fun a b => (a.1 == b.1) = false)

theorem check_iff (st : Check.St) : check st = true ↔ Distinct st := by
  unfold check Distinct
  cases keys st <;> simp

end Declaration

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
