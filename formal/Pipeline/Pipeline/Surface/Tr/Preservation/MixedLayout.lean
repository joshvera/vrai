import Pipeline.Surface.Tr.Preservation.RecordCorrespondence

/-! Experimental F0019 / #249. A label determines one scalar domain.
One assignment describes the independently evaluated source row and
the typed tuple. A single index in declaration order determines both
the source constructor name and the target injection. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout
open _root_.Surface TypedTLA
open IntLayout (Keys)

inductive Kind where
  | int
  | bool
  | tag (owner : String) (id : Nat) (labels : List String)

def Kind.Data : Kind → Type
  | .int => Int
  | .bool => Bool
  | .tag _ _ cs => Fin cs.length

def Kind.scalar : (t : Kind) → t.Data → Scalar
  | .int, n => .int n
  | .bool, b => .bool b
  | .tag o _ cs, i => .tag o (cs.get i)

def Kind.encode : (t : Kind) → t.Data → Val
  | .int, n => .int n
  | .bool, b => .bool b
  | .tag _ _ cs, i => injectV i.val cs.length (payloadV [])

def Kind.sort : Kind → SortTy
  | .int => .int
  | .bool => .bool
  | .tag o .. => .tag o

def Kind.check : Kind → Check.Ty
  | .int => .int
  | .bool => .bool
  | .tag _ id _ => .def_ id

def Kind.target : Kind → Ty
  | .int => .int
  | .bool => .bool
  | .tag _ _ cs => Front.sumTy (cs.map fun _ => .bool)

def ctors (cs : List String) : List Check.Ctor := cs.map fun x => ⟨x,[]⟩

/-- The source and checker agree on the owner and all nullary constructors.
The extra depth pays for laying out the sum, including its empty payloads. -/
def Kind.Installed (s : Schema) (st : Check.St) (width : Nat) : Kind → Prop
  | .tag o id cs =>
    cs.Nodup ∧ s.enums.lookup o = some cs ∧
    st.names.get? o = some (.def_ id) ∧ st.types[id]? = some ⟨o,.variant (ctors cs)⟩ ∧
    st.opaqueTys.contains id = false ∧ width + cs.length + 3 ≤ Front.layDepth
  | _ => True

abbrev Kinds := String → Kind
abbrev Assignment (σ : Kinds) := (x : String) → (σ x).Data

variable {σ : Kinds} {ks : Keys} {cx : Cx} {id : Nat} {s : Schema}

def fields (σ : Kinds) (ks : Keys) : List Check.Field := ks.map fun x => ⟨x,(σ x).check⟩
def types (σ : Kinds) (ks : Keys) := ks.map fun x => (σ x).target
def schema (σ : Kinds) (ks : Keys) : Env := ks.map fun x => (x,(σ x).sort)
abbrev shape (σ : Kinds) (ks : Keys) := Front.tupTy (types σ ks)
def rowOf (ks : Keys) (a : Assignment σ) : Record := ks.map fun x => (x,(σ x).scalar (a x))
def values (ks : Keys) (a : Assignment σ) := ks.map fun x => (σ x).encode (a x)
def tuple (ks : Keys) (a : Assignment σ) := tupV (values ks a)

structure Layout (σ : Kinds) (ks : Keys) (s : Schema) (cx : Cx) (id : Nat) : Prop where
  unique : ks.Nodup
  declared : s.fields = schema σ ks
  slot : cx.st.types[id]? = some ⟨s.state, .struct (fields σ ks)⟩
  clear : cx.st.opaqueTys.contains id = false
  room : ks.length + 2 ≤ Front.layDepth
  valid : ∀ x ∈ ks, (σ x).Installed s cx.st ks.length

private theorem checkedKind {t : Kind} {te c w} {st : Check.St} {pre : Schema}
    (installed : t.Installed s st w) (field : FieldType st te c)
    (src : pre.resolve false te = some t.sort) : c = t.check := by
  cases field with
  | bool =>
    change some SortTy.bool = some t.sort at src
    cases t <;> simp_all only [Kind.sort,Kind.check,Option.some.injEq,reduceCtorEq]
  | int =>
    change some SortTy.int = some t.sort at src
    cases t <;> simp_all only [Kind.sort,Kind.check,Option.some.injEq,reduceCtorEq]
  | named x p ty j hit self _ other =>
    unfold Schema.resolve at src
    simp only [typeName,one,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at src
    obtain ⟨_,⟨_,_,rfl⟩,rest⟩ := src
    split at rest
    · exact False.elim (other (by simp_all [Check.builtinTypes]))
    · exact False.elim (other (by simp_all [Check.builtinTypes]))
    · contradiction
    · simp only [Option.bind_eq_some_iff] at rest
      obtain ⟨_,_,rest⟩ := rest
      split at rest
      · cases t <;> simp [Kind.sort] at rest
      · simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
        obtain ⟨_,_,eq⟩ := rest
        cases t with
        | int | bool => simp [Kind.sort] at eq
        | tag o i cs =>
          change SortTy.tag x.text = .tag o at eq
          cases eq
          rw [installed.2.2.1] at hit
          cases hit
          rfl

private theorem checkedFields {ds : List _root_.Surface.FieldDecl} {fs w} {pre : Schema}
    (valid : ∀ x ∈ ks, (σ x).Installed s cx.st w) (typed : Fields cx.st ds fs)
    (src : ds.mapM (fun f => do
      let ty ← pre.resolve false f.ty
      guard (short f.name.text && ty != .state)
      return (f.name.text, ty)) = some (schema σ ks)) :
    fs = fields σ ks ∧ ds.map (·.name.text) = ks := by
  induction typed generalizing ks with
  | nil => cases ks <;> simp_all [schema,fields]
  | @cons d ds t ts field _ ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at src
    obtain ⟨_,⟨ty,resolved,_,_,rfl⟩,_,tail,cons⟩ := src
    cases ks with
    | nil => contradiction
    | cons x xs =>
      simp only [schema,List.map_cons,List.cons.injEq,Prod.mk.injEq] at cons
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := cons
      obtain ⟨eq,labels⟩ := ih (ks := xs) (fun y hy => valid y (.tail _ hy)) tail
      rw [checkedKind (valid _ (.head _)) field resolved,eq,List.map_cons,labels]
      exact ⟨rfl,rfl⟩

/-- As in the integer case, the record slot is derived from the source
schema and declaration pass. Each referenced variant additionally needs
its own matching, nonopaque constructor table. -/
theorem Layout.installed {decl : StructItem} {enums : List TypeItem}
    {items : List _root_.Surface.Item} {base}
    (tables : DefinedTypes items base cx.st) (mem : .struct decl ∈ items)
    (parsed : Fragment.schema decl enums = some s)
    (declared : s.fields = schema σ ks)
    (hit : cx.st.names.get? s.state = some (.def_ id))
    (clear : cx.st.opaqueTys.contains id = false)
    (valid : ∀ x ∈ ks, (σ x).Installed s cx.st ks.length) : Layout σ ks s cx id := by
  unfold Fragment.schema at parsed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at parsed
  obtain ⟨_,small,_,_,_,_,_,unique,fs,run,rfl⟩ := parsed
  change fs = _ at declared
  subst fs
  obtain ⟨j,kind,found,slot,declOk⟩ := tables.installed _ mem decl.name.text rfl
  change cx.st.names.get? decl.name.text = _ at hit
  rw [hit] at found
  cases found
  change ∃ fs, kind = .struct fs ∧ Fields cx.st decl.fields fs at declOk
  obtain ⟨_,rfl,typed⟩ := declOk
  obtain ⟨eq,labels⟩ := checkedFields valid typed run
  rw [eq] at slot
  refine ⟨?_,rfl,slot,clear,?_,valid⟩
  · rw [← labels]
    simpa [guard] using unique
  · have size : decl.fields.length ≤ 8 := by
      simp [guard] at small
      omega
    rw [← labels,List.length_map]
    unfold Front.layDepth
    omega

private theorem layTags (st : Check.St) (cs : List String) (n : Nat) (h : cs.length < n) :
    Front.layCtors st n (ctors cs) = some (cs.map fun _ => .bool) := by
  induction cs generalizing n with
  | nil => cases n with
    | zero => contradiction
    | succ => rfl
  | cons c cs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have lt := Nat.lt_of_succ_lt_succ h
      have nil : Front.layAll st n [] = some [] := by
        cases n with
        | zero => omega
        | succ => rfl
      change Front.layCtors st (n+1) (⟨c,[]⟩ :: ctors cs) = _
      rw [Front.layCtors,List.map_nil,nil,ih n lt]
      rfl

private theorem layOne {w n : Nat} {t : Kind} (h : t.Installed s cx.st w)
    (pos : 0 < n) (budget : Front.layDepth ≤ n + w + 1) :
    Front.lay cx.st n t.check = some t.target := by
  cases n with
  | zero => contradiction
  | succ n =>
    cases t with
    | int | bool => rfl
    | tag o j cs =>
      obtain ⟨_,_,_,slot,clear,room⟩ := h
      have lt : cs.length < n := by omega
      rw [Kind.check,Front.lay,clear,slot]
      simp only [Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,layTags _ _ _ lt]
      rfl

private theorem layList (h : Layout σ ks s cx id) (xs : Keys) (sub : xs ⊆ ks)
    (n : Nat) (room : xs.length < n) (budget : Front.layDepth + xs.length ≤ n + ks.length + 1) :
    Front.layAll cx.st n ((fields σ xs).map (·.ty)) = some (types σ xs) := by
  induction xs generalizing n with
  | nil => cases n with
    | zero => contradiction
    | succ => rfl
  | cons x xs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [List.length_cons] at room budget
      have one := layOne (h.valid x (sub (.head _))) (n := n) (by omega) (by omega)
      change Front.layAll cx.st (n+1) ((σ x).check :: (fields σ xs).map (·.ty)) = _
      rw [Front.layAll,one,ih (fun _ m => sub (.tail _ m)) n (by omega) (by omega)]
      rfl

theorem Layout.lay (h : Layout σ ks s cx id) : cx.lay (.def_ id) = .ok (shape σ ks) := by
  have room := h.room
  unfold Front.layDepth at room
  have run := layList h ks (fun _ hx => hx) 999 (by omega) (by unfold Front.layDepth; omega)
  unfold Cx.lay
  change (match Front.lay cx.st (999+1) (.def_ id) with
    | some τ => pure τ
    | none => throw "translator: a type elab does not lay out") = _
  rw [Front.lay,h.clear,h.slot]
  simp only [Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,run]
  rfl

theorem Layout.layout_fields (h : Layout σ ks s cx id) :
    (fields σ ks).mapM (cx.lay ·.ty) = .ok (types σ ks) := by
  have aux (xs : Keys) (sub : xs ⊆ ks) :
      (fields σ xs).mapM (cx.lay ·.ty) = .ok (types σ xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have one := layOne (h.valid x (sub (.head _))) (n := Front.layDepth) (by decide) (by omega)
      have eq : cx.lay (σ x).check = .ok (σ x).target := by rw [Cx.lay,one]; rfl
      change (⟨x,(σ x).check⟩ :: fields σ xs).mapM (fun f => cx.lay f.ty) = _
      rw [List.mapM_cons,ih (fun _ m => sub (.tail _ m))]
      simp only [eq]
      rfl
  exact aux ks (fun _ hx => hx)

theorem index (σ : Kinds) {x : String} (mem : x ∈ ks) :
    ∃ i, (fields σ ks).findIdx? (·.name == x) = some i ∧ ks[i]? = some x := by
  have yes : ((fields σ ks).findIdx? (·.name == x)).isSome := by
    rw [List.findIdx?_isSome,List.any_eq_true]
    exact ⟨⟨x,(σ x).check⟩,List.mem_map.mpr ⟨x,mem,rfl⟩,beq_self_eq_true _⟩
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp yes
  refine ⟨i,h,?_⟩
  obtain ⟨hi,e,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [fields,List.getElem_map,beq_iff_eq] at e
  exact List.getElem?_eq_some_iff.mpr ⟨by simpa [fields] using hi,e⟩

variable {Δ : TyEnv} {η : ValEnv} {a : Assignment σ}

private theorem field_term {i : Nat} {x : String} (atKey : ks[i]? = some x)
    (t : Tm .empty Δ (shape σ ks)) :
    ∃ u : Tm .empty Δ (σ x).target, Tm.field (types σ ks) i t = .ok ⟨_,u⟩ ∧
      u.e = Pipeline.fld i ks.length t.e := by
  induction ks generalizing i with
  | nil => simp at atKey
  | cons k ks ih =>
    cases ks with
    | nil =>
      cases i with
      | zero => cases Option.some.inj atKey; exact ⟨t,rfl,rfl⟩
      | succ => simp at atKey
    | cons k' tail =>
      cases i with
      | zero => cases Option.some.inj atKey; exact ⟨Tm.fst t,rfl,rfl⟩
      | succ i => exact ih (i := i) atKey (Tm.snd t)

theorem field_value {i : Nat} {x : String} (atKey : ks[i]? = some x)
    {t : Tm .empty Δ (shape σ ks)} (run : evalM elabCfg .empty η t.e = .ok (tuple ks a)) :
    ∃ u : Tm .empty Δ (σ x).target, Tm.field (types σ ks) i t = .ok ⟨_,u⟩ ∧
      evalM elabCfg .empty η u.e = .ok ((σ x).encode (a x)) := by
  obtain ⟨u,hit,eq⟩ := field_term atKey t
  refine ⟨u,hit,?_⟩
  rw [eq]
  exact Lowering.eval_fld i (vs := values ks a) run (by simp [values])
    (by simp [values,atKey])

end Pipeline.Surface.Tr.Fragment.Preservation.MixedLayout
