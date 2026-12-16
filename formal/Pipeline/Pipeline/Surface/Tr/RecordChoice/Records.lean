import Pipeline.Surface.Tr.RecordChoice.Terms
import Pipeline.Surface.Tr.Preservation.RecordFields

/-! #248. Use declaration order for the result, independently of the order
of writes. Only an omitted field may read from the spread receiver. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls
open Fragment.Preservation.IntLayout (Entries variable_at)

variable {p : Pair} {cx : Cx} {Δ : TyEnv} {k : Nat}

inductive Fill (p : Pair) (cx : Cx) (Δ : TyEnv) (k : Nat) (gs : Entries)
    (base : Option (T Δ S)) (right : Bool) (c : Column) : T Δ .int → Prop where
  | value {x e t} (hit : gs.find? (·.1.text == c.name) = some (x,some e))
      (plain : Plain cx e.sp) (rhs : Num p cx Δ k e t) : Fill p cx Δ k gs base right c t
  | short {x v} (hit : gs.find? (·.1.text == c.name) = some (x,none))
      (name : cx.locals.lookup c.name = some v) (typed : Δ v = some .int) :
      Fill p cx Δ k gs base right c ⟨.var v,.var typed⟩
  | keep {v} (miss : gs.find? (·.1.text == c.name) = none) (old : base = some v) :
      Fill p cx Δ k gs base right c (proj right v)

private theorem two (a b : Column) (f : (Check.Field × Ty) × Nat → E (STm .empty Δ))
    {x y : T Δ .int} (ha : f ((a.field,.int),0) = .ok ⟨_,x⟩)
    (hb : f ((b.field,.int),1) = .ok ⟨_,y⟩) :
    (([a.field,b.field].zip [.int,.int]).zipIdx.mapM f) = .ok [⟨_,x⟩,⟨_,y⟩] := by
  change [((a.field,.int),0),((b.field,.int),1)].mapM f = _
  rw [List.mapM_cons,List.mapM_cons,ha,hb]; rfl

variable {gs : Entries} {base : Option (T Δ S)} {x y : T Δ .int}

theorem fields (layout : Layout p cx.st)
    (a : Fill p cx Δ k gs base false p.a x) (b : Fill p cx Δ k gs base true p.b y) :
    trFields (k+3) .empty Δ cx p.fields [.int,.int] gs base = .ok [⟨_,x⟩,⟨_,y⟩] := by
  erw [trFields.eq_def]
  apply two p.a p.b
  case' ha => cases a
  case' hb => cases b
  all_goals try
    case value hit plain rhs =>
      have step := integerAt (rhs.sound layout)
      simp only [Column.field,hit]
      simp only [trDest.eq_def,plain]
      try simp only [step]
      rfl
  all_goals try
    case short hit name typed =>
      simp only [Column.field,hit,name]
      change (do let t ← varAt (Φ := .empty) (Γ := Δ) _ .int
                 pure (⟨.int,t⟩ : STm .empty Δ)) = _
      rw [variable_at typed]
      rfl
  all_goals try
    case keep miss old =>
      simp only [Column.field,miss,old]
      rfl

inductive Base (cx : Cx) (Δ : TyEnv) : Option SExpr → Option (T Δ S) → Prop where
  | new : Base cx Δ none none
  | spread {s} (h : SelfAt cx Δ s) : Base cx Δ (some (.mk .selfValue s)) (some (selfTm h))

structure Writes (p : Pair) (cx : Cx) (Δ : TyEnv) (k : Nat) (gs : Entries)
    (s : Span) (src : Option SExpr) (base : Option (T Δ S)) (x y : T Δ .int) : Prop where
  plain : Plain cx s
  ty : cx.tyAtRec cx.unit s = some (.def_ p.id)
  source : Base cx Δ src base
  left : Fill p cx Δ k gs base false p.a x
  right : Fill p cx Δ k gs base true p.b y

theorem Writes.sound {s src} (layout : Layout p cx.st)
    (h : Writes p cx Δ k gs s src base x y) (owner : Path) :
    tr (k+4) .empty Δ cx (.mk (.struct owner [] gs src) s) = .ok ⟨S,Tm.pair x y⟩ := by
  have recTy : cx.checkTy s = .ok (.def_ p.id) := by rw [Cx.checkTy,h.ty]; rfl
  have lay : cx.lay (.def_ p.id) = .ok S := by rw [Cx.lay,layout.lay]; rfl
  have ts : p.fields.mapM (fun f => cx.lay f.ty) = .ok [.int,.int] := rfl
  have fs := fields layout h.left h.right
  rw [tr,h.plain]
  simp only [recTy,Bind.bind,Except.bind,lay,layout.slot,ts]
  cases h.source with
  | new => simp only; erw [fs]; rfl
  | spread old =>
    simp only
    erw [old.read (k+1)]
    simp only [selfTm] at fs ⊢
    erw [fs]
    rfl

end Pipeline.Surface.Tr.RecordChoice
