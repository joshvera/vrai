import Pipeline.Surface.Tr.Expr

/-! F0019, #248. Arbitrary record layouts. A row follows declaration
order even when the source reorders, abbreviates or omits fields. -/
namespace Pipeline.Surface.Tr.Fragment.Families.Records
open _root_.Surface TypedTLA
open Pipeline.Surface.Front (CTy)

abbrev Entries := List (Ident × Option SExpr)
variable {Φ : FnTyEnv} {Δ : TyEnv} {cx : Cx} {k : Nat}
  {fs : List Check.Field} {ts : List Ty} {gs : Entries}

inductive Slot (k : Nat) (cx : Cx) (gs : Entries)
    (base : Option (Tm Φ Δ (Front.tupTy ts))) (f : Check.Field) (t : Ty) (j : Nat) :
    Tm Φ Δ t → Prop where
  | explicit {x e a} (found : gs.find? (·.1.text == f.name) = some (x,some e))
      (child : trDest k Φ Δ cx f.ty t e = .ok a) : Slot k cx gs base f t j a
  | localName {x v a} (found : gs.find? (·.1.text == f.name) = some (x,none))
      (name : cx.locals.lookup f.name = some v) (simple : natNested f.ty = false)
      (plain : natDest f.ty = .ok false) (read : varAt v t = .ok a) :
      Slot k cx gs base f t j a
  | constructorName {x ty i u a} (found : gs.find? (·.1.text == f.name) = some (x,none))
      (free : cx.locals.lookup f.name = none)
      (ctor : cx.resAtRec cx.unit x.span = some (.ctor ty i))
      (child : trPath k Φ Δ cx x.span = .ok u) (typed : u.tm.at? t "a field" = .ok a) :
      Slot k cx gs base f t j a
  | inherited {b a} (absent : gs.find? (·.1.text == f.name) = none)
      (spread : base = some b) (read : Tm.field ts j b = .ok ⟨t,a⟩) :
      Slot k cx gs base f t j a

/-- The lists advance together. A truncated zip cannot certify a row. -/
inductive Row (k : Nat) (cx : Cx) (gs : Entries) (base : Option (Tm Φ Δ (Front.tupTy ts))) :
    Nat → List Check.Field → List Ty → List (STm Φ Δ) → Prop where
  | nil {j} : Row k cx gs base j [] [] []
  | cons {j f t a fields types rest} : Slot k cx gs base f t j a →
      Row k cx gs base (j+1) fields types rest →
      Row k cx gs base j (f::fields) (t::types) (⟨t,a⟩::rest)

variable {base : Option (Tm Φ Δ (Front.tupTy ts))} {xs : List (STm Φ Δ)}

theorem Row.types {j us} (h : Row k cx gs base j fs us xs) : xs.map (·.ty) = us := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

private theorem ordered {j us} (h : Row k cx gs base j fs us xs)
    (run : (Check.Field × Ty) × Nat → E (STm Φ Δ))
    (one : ∀ i f t a, Slot k cx gs base f t i a → run ((f,t),i) = .ok ⟨t,a⟩) :
    ((fs.zip us).zipIdx j).mapM run = .ok xs := by
  induction h with
  | nil => rfl
  | cons slot _ ih =>
    rw [List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,one _ _ _ _ slot,ih]
    rfl

theorem fields (h : Row k cx gs base 0 fs ts xs) :
    trFields (k+1) Φ Δ cx fs ts gs base = .ok xs := by
  rw [trFields]
  apply ordered h
  intro i f t a slot
  cases slot with
  | explicit found child => simp only [found,child]; rfl
  | localName found name simple plain read =>
    simp only [found,name,simple,plain,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,read]
    rfl
  | constructorName found free ctor child typed =>
    simp only [found,free,ctor,child,Bind.bind,Except.bind,typed]
    rfl
  | inherited absent spread read => simp only [absent,spread]; exact read

structure Layout (cx : Cx) (sp : Span) (id : Nat) (name : String)
    (fs : List Check.Field) (ts : List Ty) : Prop where
  plain : cx.wantAtRec cx.unit sp = none
  ty : cx.checkTy sp = .ok (.def_ id)
  lay : cx.lay (.def_ id) = .ok (Front.tupTy ts)
  decl : cx.st.types[id]? = some ⟨name,.struct fs⟩
  types : fs.mapM (cx.lay ·.ty) = .ok ts

variable {sp : Span} {id : Nat} {name : String}

theorem construct (layout : Layout cx sp id name fs ts)
    (row : Row k cx gs (ts := ts) none 0 fs ts xs) (p : _root_.Surface.Path) (args) :
    tr (k+2) Φ Δ cx (.mk (.struct p args gs none) sp) =
      .ok ⟨Front.tupTy ts,Tm.tup ts xs row.types⟩ := by
  rw [tr,layout.plain]
  simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,fields row,
    tupOf,dite_eq_left row.types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
  rfl

theorem update (layout : Layout cx sp id name fs ts)
    {e : SExpr} {b : Tm Φ Δ (Front.tupTy ts)} {v : Var}
    (child : trAt (k+1) Φ Δ cx (Front.tupTy ts) e = .ok b) (variableBase : b.e = .var v)
    (row : Row k cx gs (some b) 0 fs ts xs) (p : _root_.Surface.Path) (args) :
    tr (k+2) Φ Δ cx (.mk (.struct p args gs (some e)) sp) =
      .ok ⟨Front.tupTy ts,Tm.tup ts xs row.types⟩ := by
  rw [tr,layout.plain]
  simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,child,
    variableBase,fields row,tupOf,dite_eq_left row.types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
  rfl

/-- A computed spread is bound once. Overrides translate in the extended
environment and inherited fields read the bound tuple. -/
theorem computed (layout : Layout cx sp id name fs ts)
    {e : SExpr} {b : Tm Φ Δ (Front.tupTy ts)}
    (child : trAt (k+1) Φ Δ cx (Front.tupTy ts) e = .ok b)
    (nonvar : ∀ v, b.e ≠ .var v)
    {bv : Tm Φ (Δ.extend (cx.name "__base") (Front.tupTy ts)) (Front.tupTy ts)}
    {ys : List (STm Φ (Δ.extend (cx.name "__base") (Front.tupTy ts)))}
    (bound : varAt (cx.name "__base") (Front.tupTy ts) = .ok bv)
    (row : Row k cx gs (some bv) 0 fs ts ys) (p : _root_.Surface.Path) (args) :
    tr (k+2) Φ Δ cx (.mk (.struct p args gs (some e)) sp) =
      .ok ⟨Front.tupTy ts,Tm.letIn (cx.name "__base") b (Tm.tup ts ys row.types)⟩ := by
  rw [tr,layout.plain]
  simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,child,bound,
    fields row,tupOf,dite_eq_left row.types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
  rfl

end Pipeline.Surface.Tr.Fragment.Families.Records
