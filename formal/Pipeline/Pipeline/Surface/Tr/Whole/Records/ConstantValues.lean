import Pipeline.Surface.Tr.Whole.Records.Constants

/-! Read a checked constant at the caller's actual fuel. Expected terms are
built from source literals and the *typed* label positions, independently of tr.
A nested read uses the caller's function key, even in the root unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Constants
open _root_.Surface TypedTLA

inductive Value where
  | flag (b : Bool)
  | number (n : Int)
  | label (id i : Nat)
  | labels (id : Nat) (is : List Nat)

def Value.check : Value → Check.Ty
  | .flag _ => .bool
  | .number _ => .int
  | .label id _ => .def_ id
  | .labels id _ => .set (.def_ id)

def Value.layout : Value → Ty
  | .flag _ => .bool
  | .number _ => .int
  | .label .. => .atom
  | .labels .. => .set .atom

def Value.term (Φ : FnTyEnv) (Γ : TyEnv) : (v : Value) → Tm Φ Γ v.layout
  | .flag b => Tm.boolLit b
  | .number n => Tm.intLit n
  | .label _ i => Tm.atomLit i
  | .labels _ is => setLit .atom (is.map Tm.atomLit)

structure Site where
  cx : Cx
  sp : Span
  binding : Binding
  fuel : Nat
  value : Value

def own (cx : Cx) (b : Binding) : Cx :=
  { cx with unit := 0, locals := [], self := none, consts := b.key :: cx.consts }

structure Resolved (s : Site) : Prop where
  resolution : s.cx.resAtRec s.cx.unit s.sp = some (.const s.binding.key)
  inactive : s.cx.consts.contains s.binding.key = false
  type : s.cx.tyAtRec s.cx.unit s.sp = some s.binding.ty
  expected : s.binding.ty = s.value.check
  layout : Front.lay s.cx.st Front.layDepth s.binding.ty = some s.value.layout

structure Read (cs : List Binding) (s : Site) : Prop extends Resolved s where
  member : s.binding ∈ cs
  slot : Slot s.cx.st s.binding
  dest : ∀ Φ Γ, trDest s.fuel Φ Γ (own s.cx s.binding) s.binding.ty s.value.layout
    s.binding.value = .ok (s.value.term Φ Γ)
  path : ∀ Φ Γ, trPath (s.fuel+1) Φ Γ s.cx s.sp = .ok ⟨s.value.layout,s.value.term Φ Γ⟩

structure Label (ds : List Atoms.Binding) (cx : Cx) (id i : Nat) (x : Ident) (sp : Span) : Prop where
  position : ∃ d ∈ ds, d.id = id ∧ d.labels[i]? = some x.text
  resolution : cx.resAtRec cx.unit sp = some (.atom id i)
  type : cx.tyAtRec cx.unit sp = some (.def_ id)

def pathAt (x : Ident) (sp : Span) : SExpr := .mk (.path ⟨[x],sp⟩) sp

inductive Labels (ds : List Atoms.Binding) (cx : Cx) (id : Nat) :
    Nat → List SExpr → List Nat → Prop where
  | nil (domain : ∃ d ∈ ds, d.id = id) : Labels ds cx id (k+1) [] []
  | cons (head : Label ds cx id i x sp) (tail : Labels ds cx id (k+3) es is) :
      Labels ds cx id (k+4) (pathAt x sp :: es) (i :: is)

/-- Indexed by the fuel of tr. A reference spends one step each on tr,
trPath, trDest and trAt. Only a source subtree can supply the remaining reads. -/
inductive Source (ds : List Atoms.Binding) (cs : List Binding) :
    Cx → Nat → SExpr → Value → List Site → Prop where
  | flag {cx : Cx} (type : cx.tyAtRec cx.unit sp = some .bool) :
      Source ds cs cx (k+1) (.mk (.bool b) sp) (.flag b) []
  | number {cx : Cx} (type : cx.tyAtRec cx.unit sp = some .int) :
      Source ds cs cx (k+1) (.mk (.int n) sp) (.number n) []
  | label {id : Nat} (hit : Label ds cx id i x sp) :
      Source ds cs cx (k+2) (pathAt x sp) (.label id i) []
  | labels {id : Nat} {cx : Cx} (type : cx.tyAtRec cx.unit sp = some (.set (.def_ id)))
      (lay : Front.lay cx.st Front.layDepth (.set (.def_ id)) = some (.set .atom))
      (members : Labels ds cx id k es is) :
      Source ds cs cx (k+1) (.mk (.set es) sp) (.labels id is) []
  | ref {x : Ident} {b : Binding} (mem : b ∈ cs) (name : x.text = b.key)
      (hit : Resolved ⟨cx,sp,b,k+2,v⟩)
      (child : Source ds cs (own cx b) k b.value v uses) :
      Source ds cs cx (k+4) (pathAt x sp) v (⟨cx,sp,b,k+2,v⟩ :: uses)

variable {ds : List Atoms.Binding} {cs : List Binding} {cx : Cx} {k : Nat}
  {v : Value} {uses : List Site} {e : SExpr}

def Translated (cx : Cx) (k : Nat) (e : SExpr) (v : Value) :=
  ∀ Φ Γ, tr k Φ Γ cx e = .ok ⟨v.layout,v.term Φ Γ⟩

theorem Translated.dest (h : Translated cx k e v) (plain : NamedLt.Plain cx.st) :
    ∀ Φ Γ, trDest (k+2) Φ Γ cx v.check v.layout e = .ok (v.term Φ Γ) := by
  intro Φ Γ
  have hit := h Φ Γ
  cases v <;> rw [trDest,plain.want (c := cx)] <;>
    simp only [Value.layout,Value.check] at * <;>
    simp only [trAt,hit,natNested,mentionsNat,natDest,Bind.bind,Except.bind,pure,Except.pure] <;> rfl

theorem Label.term {id i x sp} (h : Label ds cx id i x sp)
    (plain : NamedLt.Plain cx.st) (tables : Atoms.Tables cx.st ds) :
    Translated cx (k+2) (pathAt x sp) (.label id i) := by
  intro Φ Γ
  obtain ⟨d,mem,rfl,_⟩ := h.position
  have base : cx.atomBase d.id = 0 := by
    rw [Cx.atomBase,(tables.slot d mem).labels,tables.bases]; rfl
  rw [pathAt,tr.eq_def]
  simp only [plain.want (c := cx),trPath,Cx.res,h.resolution,Bind.bind,Except.bind,
    pure,Except.pure,base,Nat.zero_add]
  rfl

theorem Labels.terms {id es is} (h : Labels ds cx id k es is)
    (plain : NamedLt.Plain cx.st) (tables : Atoms.Tables cx.st ds) (Φ Γ) :
    trListAt k Φ Γ cx .atom es = .ok (is.map Tm.atomLit) := by
  induction h with
  | nil => rw [trListAt]; rfl
  | @cons i x sp k es is head tail ih =>
    have hit := head.term (k := k) plain tables Φ Γ
    rw [trListAt,ih,trAt.eq_def]
    simp only [hit]
    rfl

theorem Read.ofSource {sp b} (hit : Resolved ⟨cx,sp,b,k+2,v⟩) (mem : b ∈ cs)
    (slot : Slot cx.st b) (plain : NamedLt.Plain cx.st)
    (child : Translated (own cx b) k b.value v) : Read cs ⟨cx,sp,b,k+2,v⟩ := by
  have dest : ∀ Φ Γ, trDest (k+2) Φ Γ (own cx b) b.ty v.layout b.value =
      .ok (v.term Φ Γ) := by
    rw [show b.ty = v.check from hit.expected]
    exact child.dest plain
  refine ⟨hit,mem,slot,dest,?_⟩
  intro Φ Γ
  obtain ⟨res,off,ty,_,lay⟩ := hit
  dsimp only at *
  rw [trPath.eq_def]
  unfold own at dest
  simp only [Cx.res,res,slot.source,Binding.definition,off,Bool.false_eq_true,↓reduceIte,
    Cx.tyAt,Cx.checkTy,ty,Cx.lay,lay,Bind.bind,Except.bind,pure,Except.pure,dest]

theorem Source.sound (h : Source ds cs cx k e v uses)
    (plain : NamedLt.Plain cx.st) (tables : Atoms.Tables cx.st ds)
    (slots : ∀ b ∈ cs, Slot cx.st b) :
    Translated cx k e v ∧ ∀ s ∈ uses, s.cx.st = cx.st ∧ Read cs s := by
  induction h with
  | flag =>
    refine ⟨fun Φ Γ => ?_,by simp⟩
    rw [tr.eq_def]; simp only [plain.want]; rfl
  | number ty =>
    refine ⟨fun Φ Γ => ?_,by simp⟩
    rw [tr.eq_def]; simp only [plain.want,bvAt,ty]; rfl
  | label hit => exact ⟨hit.term plain tables,by simp⟩
  | labels ty lay members =>
    refine ⟨fun Φ Γ => ?_,by simp⟩
    rw [tr.eq_def]
    simp only [plain.want,Cx.tyAt,Cx.checkTy,ty,Cx.lay,lay,Bind.bind,Except.bind,pure,
      Except.pure,members.terms plain tables Φ Γ]
    rfl
  | ref mem name hit child ih =>
    obtain ⟨term,reads⟩ := ih plain tables slots
    have read := Read.ofSource hit mem (slots _ mem) plain term
    constructor
    · intro Φ Γ
      rw [pathAt,tr.eq_def]
      simp only [plain.want]
      exact read.path Φ Γ
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | rest
      · exact ⟨rfl,read⟩
      · exact reads s rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.Constants
