import Pipeline.Surface.Tr.FragmentRecord
import Pipeline.Surface.Tr.Preservation.Source
import Pipeline.Surface.Tr.Expr
import Pipeline.Lowering.Sim
import Std.Do
import Std.Tactic.Do

/-! Experimental F0019 / #249. Use the same declaration order for source
records, checker slots and right-nested Typed TLA tuples. Field projection
uses the actual translator index, including the unboxed last component. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
open _root_.Surface TypedTLA Std.Do

abbrev Keys := List String
abbrev Assignment := String → Int

def fields (ks : Keys) : List Check.Field := ks.map fun x => ⟨x,.int⟩
def types (ks : Keys) : List Ty := ks.map fun _ => .int
abbrev shape (ks : Keys) := Front.tupTy (types ks)
def rowOf (ks : Keys) (a : Assignment) : Record := ks.map fun x => (x,.int (a x))
def values (ks : Keys) (a : Assignment) := ks.map fun x => Val.int (a x)
def tuple (ks : Keys) (a : Assignment) := tupV (values ks a)

variable {ks : Keys} {cx : Cx} {id : Nat} {Δ : TyEnv} {η : ValEnv} {a : Assignment}

structure Layout (ks : Keys) (cx : Cx) (id : Nat) : Prop where
  unique : ks.Nodup
  slot : ∃ owner, cx.st.types[id]? = some ⟨owner, .struct (fields ks)⟩
  clear : cx.st.opaqueTys.contains id = false
  room : ks.length + 2 ≤ Front.layDepth

/-- The source schema and the declaration table force the same ordered
integer layout. Body-specific span lookups remain separate premises. -/
theorem Layout.installed {decl : StructItem} {enums : List TypeItem}
    {s : Schema} {items : List _root_.Surface.Item} {base}
    (tables : DefinedTypes items base cx.st) (mem : .struct decl ∈ items)
    (parsed : Fragment.schema decl enums = some s)
    (ints : s.fields = ks.map fun x => (x,SortTy.int))
    (hit : cx.st.names.get? s.state = some (.def_ id))
    (clear : cx.st.opaqueTys.contains id = false) : Layout ks cx id := by
  unfold Fragment.schema at parsed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at parsed
  obtain ⟨_,small,_,_,_,_,_,unique,fs,run,rfl⟩ := parsed
  change fs = _ at ints
  subst fs
  obtain ⟨j,kind,found,slot,declOk⟩ := tables.installed _ mem decl.name.text rfl
  change cx.st.names.get? decl.name.text = _ at hit
  rw [hit] at found
  cases found
  change ∃ fs, kind = .struct fs ∧ Fields cx.st decl.fields fs at declOk
  obtain ⟨_,rfl,typed⟩ := declOk
  obtain ⟨eq,labels⟩ := IntRecord.int_fields typed run
  rw [eq] at slot
  refine ⟨?_,⟨_,slot⟩,clear,?_⟩
  · rw [← labels]
    simpa [guard] using unique
  · have size : decl.fields.length ≤ 8 := by
      simp [guard] at small
      omega
    rw [← labels,List.length_map]
    unfold Front.layDepth
    omega

private theorem layInts (st : Check.St) (ks : Keys) (n : Nat) (h : ks.length < n) :
    Front.layAll st n ((fields ks).map (·.ty)) = some (types ks) := by
  induction ks generalizing n with
  | nil => cases n with
    | zero => contradiction
    | succ n => rfl
  | cons k ks ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have h' : ks.length < n := Nat.lt_of_succ_lt_succ h
      have t : Front.lay st n .int = some .int := by
        cases n with
        | zero => omega
        | succ => rfl
      change Front.layAll st (n+1) (.int :: (fields ks).map (·.ty)) = some (.int :: types ks)
      rw [Front.layAll,t,ih n h']
      rfl

theorem Layout.lay (h : Layout ks cx id) : cx.lay (.def_ id) = .ok (shape ks) := by
  obtain ⟨owner,slot⟩ := h.slot
  have length : ks.length < 999 := Nat.lt_of_succ_le (Nat.le_of_succ_le_succ h.room)
  unfold Cx.lay
  change (match Front.lay cx.st (999+1) (.def_ id) with
    | some τ => pure τ
    | none => throw "translator: a type elab does not lay out") = _
  rw [Front.lay,h.clear,slot]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
    layInts _ _ _ length]
  rfl

theorem layout_fields (cx : Cx) (ks : Keys) :
    (fields ks).mapM (cx.lay ·.ty) = .ok (types ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (⟨k,.int⟩ :: fields ks).mapM (fun f => cx.lay f.ty) = _
    rw [List.mapM_cons, ih]
    rfl

theorem row_lookup {x : String} (mem : x ∈ ks) (a : Assignment) :
    (rowOf ks a).lookup x = some (.int (a x)) := by
  induction ks with
  | nil => contradiction
  | cons y ys ih =>
    change List.lookup x ((y, Scalar.int (a y)) :: rowOf ys a) = _
    by_cases h : x = y
    · simp [h]
    · simp [List.lookup_cons,show (x == y) = false by simp [h],ih ((List.mem_cons.mp mem).resolve_left h)]

theorem index {x : String} (mem : x ∈ ks) :
    ∃ i, (fields ks).findIdx? (·.name == x) = some i ∧ ks[i]? = some x := by
  have yes : ((fields ks).findIdx? (·.name == x)).isSome := by
    rw [List.findIdx?_isSome,List.any_eq_true]
    exact ⟨⟨x,.int⟩,List.mem_map.mpr ⟨x,mem,rfl⟩,beq_self_eq_true _⟩
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp yes
  refine ⟨i,h,?_⟩
  obtain ⟨hi,e,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [fields,List.getElem_map,beq_iff_eq] at e
  exact List.getElem?_eq_some_iff.mpr ⟨by simpa [fields] using hi,e⟩

theorem field_term {i : Nat} {x : String} (atKey : ks[i]? = some x)
    (t : Tm .empty Δ (shape ks)) :
    ∃ u : Tm .empty Δ .int, Tm.field (types ks) i t = .ok ⟨.int,u⟩ ∧
      u.e = Pipeline.fld i ks.length t.e := by
  induction ks generalizing i with
  | nil => simp at atKey
  | cons k ks ih =>
    cases ks with
    | nil =>
      cases i with
      | zero => exact ⟨t,rfl,rfl⟩
      | succ => simp at atKey
    | cons k' tail =>
      cases i with
      | zero => exact ⟨Tm.fst t,rfl,rfl⟩
      | succ i => exact ih (i := i) atKey (Tm.snd t)

theorem field_value {i : Nat} {x : String} (atKey : ks[i]? = some x)
    {t : Tm .empty Δ (shape ks)} (run : evalM elabCfg .empty η t.e = .ok (tuple ks a)) :
    ∃ u : Tm .empty Δ .int, Tm.field (types ks) i t = .ok ⟨.int,u⟩ ∧
      evalM elabCfg .empty η u.e = .ok (.int (a x)) := by
  obtain ⟨u,hit,eq⟩ := field_term atKey t
  refine ⟨u,hit,?_⟩
  rw [eq]
  exact Lowering.eval_fld i (vs := values ks a) run (by simp [values])
    (by simp [values,atKey])

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
