import Pipeline.Surface.Tr.Preservation.Source
import Pipeline.Surface.Tr.FragmentActionTerms
import Pipeline.SymEval

/-!
# Experimental #249, a singleton Int receiver

The inductive cases describe syntax and the required span lookups. Neither
translation success nor evaluation agreement is a premise. The two fuel
indices count #248 expression descent and actual translator descent.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface TypedTLA
open Witness.Action (FieldLayout project_field)
open Capture (at_int)

abbrev Γ := Pipeline.Model.selfTy .int
abbrev Term := Tm .empty Γ
abbrev Step := Ta .empty Γ .int

def row (key : String) (n : Int) : Record := [(key, .int n)]
def receiver (key : String) (n : Int) : Locals := [("self", .state (row key n))]
def targetEnv (n : Int) := Pipeline.Model.env (.int n)

/-- The receiver and every currently visible integer local have
the same values in the two environments. Source lookup is lexical,
including when two declarations have the same spelling. -/
structure RelatedEnv (key : String) (cx : Cx) (ρ : Locals) (η : ValEnv) : Prop where
  self : ∃ n, ρ.lookup "self" = some (.state (row key n)) ∧ η "self" = some (.int n)
  names : ∀ x, cx.locals.lookup x = some (cx.name x) →
    ∃ i, ρ.lookup x = some (.scalar (.int i)) ∧ η (cx.name x) = some (.int i)

theorem RelatedEnv.start (key : String) (n : Int) (st : Check.St) :
    RelatedEnv key (Capture.stepCx st) (receiver key n) (targetEnv n) :=
  ⟨⟨n,rfl,rfl⟩, fun _ hit => by cases hit⟩

theorem RelatedEnv.extend {key cx ρ η} (env : RelatedEnv key cx ρ η) {x : String}
    (src : x ≠ "self") (dst : cx.name x ≠ "self") (i : Int) :
    RelatedEnv key (cx.bind x) ((x,.scalar (.int i)) :: ρ) (η.extend (cx.name x) (.int i)) := by
  constructor
  · obtain ⟨n,a,b⟩ := env.self
    exact ⟨n,by simp [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm src),a],by simp [ValEnv.extend,Ne.symm dst,b]⟩
  · intro y hit
    by_cases eq : y = x
    · subst y
      exact ⟨i,by simp,by simp [ValEnv.extend,Cx.name,Cx.bind,Cx.bindVar]⟩
    have apart : cx.name y ≠ cx.name x := by simp [Cx.name,eq]
    have old : cx.locals.lookup y = some (cx.name y) := by
      simpa [Cx.bind,Cx.bindVar,List.lookup,beq_eq_false_iff_ne.mpr eq,Cx.name] using hit
    obtain ⟨j,u,v⟩ := env.names y old
    exact ⟨j,by simp [List.lookup,beq_eq_false_iff_ne.mpr eq,u],show η.extend _ _ (cx.name y) = _ by
      simp [ValEnv.extend,apart,v]⟩

structure Layout (s : Schema) (id : Nat) (cx : Cx) (key : String) : Prop where
  fields : s.fields = [(key, .int)]
  target : FieldLayout id cx s.state key
  self : cx.self = some "self"

def varTerm {Δ : TyEnv} {x : String} (h : Δ x = some .int) : Tm .empty Δ .int :=
  ⟨.var x, .var h⟩

def noteAt (ty : Check.Ty) (cx : Cx) (p : Span) : Option _root_.Surface.TypeExpr → E Check.Ty
  | none => .ok ty
  | some ann => cx.letAnnotation ann p

/-- A guard can inherit integer locals from the scope outside a quantifier.
Prefer the current target for the binder and block locals. In either case
the read rule still requires the actual lexical lookup and type. -/
abbrev intTarget : Option String → Cx → String → Var
  | none => Cx.name
  | some fn => fun cx x =>
    if cx.locals.lookup x = some (cx.name x) then cx.name x else fn ++ "." ++ x

theorem intTarget_bind (parent : Option String) (cx : Cx) (x : String) :
    intTarget parent (cx.bind x) x = cx.name x := by
  cases parent <;> simp [intTarget,Cx.bind,Cx.bindVar,Cx.name]

theorem intTarget_other (parent : Option String) (cx : Cx) {x y : String} (ne : y ≠ x) :
    intTarget parent (cx.bind x) y = intTarget parent cx y := by
  cases parent <;>
    simp [intTarget,Cx.bind,Cx.bindVar,Cx.name,List.lookup,beq_eq_false_iff_ne.mpr ne] <;> rfl

/-- A scalar expression in a lexical scope. Grouping and a nonempty block
preserve the result sort of the tail, independently of the initializer sort.
The source descends once per block. Translation also spends fuel per binding.
A flattened sum needs only the bit-vector dispatch at intermediate spans. -/
inductive ScopedScalar (target : Cx → String → Var) (id : Nat) (key : String) : Cx → (Δ : TyEnv) → List String →
    (ty : Ty) → Nat → Nat → SExpr → Tm .empty Δ ty → Prop
  | lit {cx Δ flags d k sp} (n : Int) (plain : bvAt cx sp = none) :
      ScopedScalar target id key cx Δ flags .int (d+1) (k+1) (.mk (.int n) sp) (Tm.intLit n)
  | negative {cx Δ flags d k p sp} (n : Int) (fits : i64 n = true) (plain : bvAt cx sp = none) :
      ScopedScalar target id key cx Δ flags .int (d+2) (k+1) (.mk (.unary .neg (.mk (.int n) p)) sp) (negIntLit n)
  | read {cx Δ flags d k p sp} (x : Ident)
      (hit : cx.resAtRec cx.unit p = some (.local_ x.text))
      (bound : cx.locals.lookup x.text = some (target cx x.text))
      (typed : Δ (target cx x.text) = some .int) :
      ScopedScalar target id key cx Δ flags .int (d+1) (k+2) (.mk (.path ⟨[x],p⟩) sp)
        (varTerm typed)
  | field {cx Δ flags d k base sp} (x : Ident) (name : x.text = key)
      (slot : Δ "self" = some .int) (hit : cx.tyAtRec cx.unit base = some (.def_ id)) :
      ScopedScalar target id key cx Δ flags .int (d+2) (k+3) (.mk (.field (.mk .selfValue base) x) sp) (varTerm slot)
  | op {cx Δ flags d k l r a b} (sp : Span) (add : Bool)
      (left : ScopedScalar target id key cx Δ flags .int d k l a) (right : ScopedScalar target id key cx Δ flags .int d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      ScopedScalar target id key cx Δ flags .int (d+1) (k+3) (.mk (.binary (if add then .add else .sub) l r) sp)
        (if add then Tm.add a b else Tm.sub a b)

  | flag {cx Δ flags d k} (sp : Span) (b : Bool) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+1) (.mk (.bool b) sp) (Tm.boolLit b)
  | lt {cx Δ flags d k l r a b} (sp : Span)
      (left : ScopedScalar target id key cx Δ flags .int d k l a) (right : ScopedScalar target id key cx Δ flags .int d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+3) (.mk (.binary .lt l r) sp) (Tm.lt a b)

  | conj {cx Δ flags d k l r a b} (sp : Span)
      (left : ScopedScalar target id key cx Δ flags .bool d k l a) (right : ScopedScalar target id key cx Δ flags .bool d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+3) (.mk (.binary .and l r) sp) (Tm.and a b)

  | group {cx Δ flags ty d k e t} (sp inner : Span) (arg : ScopedScalar target id key cx Δ flags ty d k e t) :
      ScopedScalar target id key cx Δ flags ty (d+1) (k+2) (.mk (.block (.mk [] e inner)) sp) t
  | neg {cx Δ flags d k e t} (sp : Span) (arg : ScopedScalar target id key cx Δ flags .bool d k e t) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+2) (.mk (.unary .not e) sp) (Tm.not t)
  | equal {cx Δ flags d k l r a b} (sp : Span)
      (left : ScopedScalar target id key cx Δ flags .bool d (k+1) l a) (right : ScopedScalar target id key cx Δ flags .bool d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+3) (.mk (.binary .eq l r) sp) (Tm.eq a b)
  | intEq {cx Δ flags d k l r a b} (sp : Span)
      (left : ScopedScalar target id key cx Δ flags .int d (k+1) l a) (right : ScopedScalar target id key cx Δ flags .int d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+3) (.mk (.binary .eq l r) sp) (Tm.eq a b)

  | flagRead {cx : Cx} {Δ : TyEnv} {flags : List String} {d k p sp} (x : Ident)
      (live : x.text ∈ flags) (hit : cx.resAtRec cx.unit p = some (.local_ x.text))
      (bound : cx.locals.lookup x.text = some (cx.name x.text))
      (typed : Δ (cx.name x.text) = some .bool) :
      ScopedScalar target id key cx Δ flags .bool (d+1) (k+2) (.mk (.path ⟨[x],p⟩) sp)
        ⟨.var (cx.name x.text),.var typed⟩
  | bindFlag {cx : Cx} {Δ : TyEnv} {flags : List String} {ty : Ty} {d k}
      {v : SExpr} {t ss e} {x : Ident} {r : Tm .empty (Δ.extend (cx.name x.text) .bool) ty}
      {p pat stmt inner outer : Span}
      {ann : Option _root_.Surface.TypeExpr}
      (name : one ⟨[x],p⟩ = some x.text) (fresh : x.text ≠ "self")
      (label : ann.all (fun a => typeName a == some "Bool") = true)
      (note : noteAt .bool cx v.sp ann = .ok .bool)
      (init : ScopedScalar target id key cx Δ flags .bool d k v t)
      (rest : ScopedScalar target id key (cx.bind x.text) (Δ.extend (cx.name x.text) .bool)
        (x.text :: flags) ty (d+1) (k+2) (.mk (.block (.mk ss e inner)) outer) r) :
      ScopedScalar target id key cx Δ flags ty (d+1) (k+3) (.mk (.block (.mk
          (.let_ (.mk (.path ⟨[x],p⟩) pat) ann v stmt :: ss) e inner)) outer)
        (Tm.letIn (cx.name x.text) t r)
  | bindInt {cx : Cx} {Δ : TyEnv} {flags : List String} {ty : Ty} {d k}
      {v : SExpr} {t ss e} {x : Ident} {r : Tm .empty (Δ.extend (cx.name x.text) .int) ty}
      {p pat stmt inner outer : Span}
      {ann : Option _root_.Surface.TypeExpr}
      (name : one ⟨[x],p⟩ = some x.text) (fresh : x.text ≠ "self")
      (label : ann.all (fun a => typeName a == some "Int") = true)
      (note : noteAt .int cx v.sp ann = .ok .int)
      (init : ScopedScalar target id key cx Δ flags .int d k v t)
      (rest : ScopedScalar target id key (cx.bind x.text) (Δ.extend (cx.name x.text) .int)
        (x.text :: flags) ty (d+1) (k+2) (.mk (.block (.mk ss e inner)) outer) r) :
      ScopedScalar target id key cx Δ flags ty (d+1) (k+3) (.mk (.block (.mk
          (.let_ (.mk (.path ⟨[x],p⟩) pat) ann v stmt :: ss) e inner)) outer)
        (Tm.letIn (cx.name x.text) t r)

abbrev ScalarAt := ScopedScalar Cx.name

abbrev Number (id : Nat) (cx : Cx) (key : String) (Δ : TyEnv) :=
  ScalarAt id key cx Δ [] .int

abbrev GuardAt (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv) (flags : List String) :=
  ScalarAt id key cx Δ flags .bool

abbrev Guard (id : Nat) (cx : Cx) (key : String) (Δ : TyEnv) := GuardAt id key cx Δ []

variable {Δ : TyEnv} {ρ : Locals} {η : ValEnv} {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {e : SExpr}

private theorem variable_ok {x : String} {ty} (slot : Δ x = some ty) :
    Tm.var (Φ := .empty) (Γ := Δ) x = .ok ⟨ty,⟨.var x, .var slot⟩⟩ := by
  unfold Tm.var
  split <;> rename_i he <;> rw [slot] at he
  · cases he; rfl
  · contradiction

variable {flags : List String}

private theorem flagTr {ann t} {v : SExpr}
    (note : noteAt .bool cx v.sp ann = .ok .bool)
    (init : tr k .empty Δ cx v = .ok ⟨.bool,t⟩) :
    trLetValue (k+1) .empty Δ cx ann v = .ok ⟨.bool,t⟩ := by
  cases ann with
  | none => rw [trLetValue] <;> simp [init]
  | some a =>
    rw [trLetValue]
    simp only [noteAt] at note
    simp [note,init] <;> rfl

private theorem intTr {ann t} {v : SExpr}
    (note : noteAt .int cx v.sp ann = .ok .int)
    (init : tr k .empty Δ cx v = .ok ⟨.int,t⟩) :
    trLetValue (k+1) .empty Δ cx ann v = .ok ⟨.int,t⟩ := by
  cases ann with
  | none => rw [trLetValue] <;> simp [init]
  | some a =>
    rw [trLetValue]
    simp only [noteAt] at note
    simp [note,init] <;> rfl

theorem ScalarAt.translate {target ty t} (h : ScopedScalar target id key cx Δ flags ty d k e t)
    (layout : Layout s id cx key) (extra : Nat) :
    tr (extra+k) .empty Δ cx e = .ok ⟨ty,t⟩ := by
  induction h generalizing extra with
  | lit n plain | negative n _ plain =>
    rw [← Nat.add_assoc, tr, layout.target.plain.want]
    simp only [plain]
    rfl
  | @read cx Δ flags d k p sp x hit bound typed =>
    have resolved : cx.res p = .ok (.local_ x.text) := by rw [Cx.res, hit]; rfl
    rw [← Nat.add_assoc, tr, layout.target.plain.want]
    simp only [trPath, Bind.bind, Except.bind, resolved, bound]
    exact variable_ok typed
  | @field cx Δ flags d k base sp x name slot hit =>
    apply project_field (extra+k+1) sp (e := .mk .selfValue base) layout.target name hit
    rw [tr, layout.target.plain.want]
    simp only [layout.self]
    exact variable_ok slot
  | @op cx Δ flags d k l r a b sp add _ _ vl vr il ir =>
    rw [Nat.add_assoc .. |>.symm, tr, layout.target.plain.want]
    change trBinary (extra+k+2) .empty Δ cx _ l r = _
    have more := il layout (extra+1)
    rw [Nat.add_right_comm] at more
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [trBinary] <;>
      simp only [vl, vr, more, at_int _ (il layout extra), at_int _ (ir layout extra)] <;> rfl

  | group _ _ _ ih =>
    rw [← Nat.add_assoc, tr, layout.target.plain.want]
    simp only [trBlock,ih layout extra]

  | flag => rw [← Nat.add_assoc, tr, layout.target.plain.want]; rfl
  | @lt cx Δ flags d k l r a b sp _ _ vl vr il ir =>
    rw [← Nat.add_assoc, tr, layout.target.plain.want]
    change trBinary (extra+k+2) .empty Δ cx .lt l r = _
    rw [trBinary]
    simp only [vl, vr, at_int _ (il layout extra), at_int _ (ir layout extra)]
    rfl

  | @conj cx Δ flags d k l r a b sp _ _ vl vr il ir =>
    specialize il layout extra
    specialize ir layout extra
    rw [← Nat.add_assoc, tr, layout.target.plain.want]
    change trBinary (extra+k+2) .empty Δ cx .and l r = _
    rw [trBinary]
    simp only [vl, vr, trAt.eq_def, il, ir]
    rfl

  | neg _ _ ih =>
    rw [← Nat.add_assoc, tr,layout.target.plain.want]
    simp only [trAt.eq_def,ih layout extra]; rfl
  | @equal cx Δ flags d k l r a b sp _ _ vl vr il ir =>
    rw [← Nat.add_assoc, tr,layout.target.plain.want]
    change trBinary (extra+k+2) .empty Δ cx .eq l r = _
    rw [trBinary]
    specialize il layout extra
    rw [← Nat.add_assoc] at il
    simp only [vl,vr,il,Bind.bind,Except.bind,trAt.eq_def,ir layout extra]
    rfl
  | @intEq cx Δ flags d k l r a b sp _ _ vl vr il ir =>
    rw [← Nat.add_assoc, tr,layout.target.plain.want]
    change trBinary (extra+k+2) .empty Δ cx .eq l r = _
    rw [trBinary]
    specialize il layout extra
    rw [← Nat.add_assoc] at il
    simp only [vl,vr,il,Bind.bind,Except.bind,at_int _ (ir layout extra)]
    rfl

  | @flagRead cx Δ flags d k p sp x _ hit bound typed =>
    have resolved : cx.res p = .ok (.local_ x.text) := by rw [Cx.res,hit]; rfl
    rw [← Nat.add_assoc, tr,layout.target.plain.want]
    simp only [trPath,Bind.bind,Except.bind,resolved,bound]
    exact variable_ok typed
  | @bindFlag cx Δ flags ty d k v t ss e x r p pat stmt inner outer ann _ _ _ note _ _ il ir =>
    have ext : Layout s id (cx.bind x.text) key :=
      ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
    specialize ir ext extra
    rw [← Nat.add_assoc, tr,ext.target.plain.want] at ir
    rw [← Nat.add_assoc, tr,layout.target.plain.want]
    change trBlock (extra+k+2) .empty Δ cx _ _ = _
    rw [trBlock.eq_def]
    simp only [flagTr note (il layout extra), Bind.bind, Except.bind,ir]
    rfl

  | @bindInt cx Δ flags ty d k v t ss e x r p pat stmt inner outer ann _ _ _ note _ _ il ir =>
    have ext : Layout s id (cx.bind x.text) key :=
      ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
    specialize ir ext extra
    rw [← Nat.add_assoc, tr,ext.target.plain.want] at ir
    rw [← Nat.add_assoc, tr,layout.target.plain.want]
    change trBlock (extra+k+2) .empty Δ cx _ _ = _
    rw [trBlock.eq_def]
    simp only [intTr note (il layout extra), Bind.bind, Except.bind,ir]
    rfl

theorem Number.translate {t} (h : Number id cx key Δ d k e t) (layout : Layout s id cx key)
    (extra : Nat) : tr (extra+k) .empty Δ cx e = .ok ⟨.int,t⟩ :=
  ScalarAt.translate h layout extra

theorem Number.term {t} (h : Number id cx key Δ d k e t) (layout : Layout s id cx key) :
    tr k .empty Δ cx e = .ok ⟨.int,t⟩ := by
  simpa only [Nat.zero_add] using h.translate layout 0

theorem GuardAt.term {target t} (h : ScopedScalar target id key cx Δ flags .bool d k e t) (layout : Layout s id cx key) :
    tr k .empty Δ cx e = .ok ⟨.bool,t⟩ := by
  simpa only [Nat.zero_add] using ScalarAt.translate h layout 0

theorem Guard.lit {d k} (sp : Span) (b : Bool) :
    Guard id cx key Δ (d+1) (k+1) (.mk (.bool b) sp) (Tm.boolLit b) :=
  .flag sp b

theorem Guard.term {t} (h : Guard id cx key Δ d k e t) (layout : Layout s id cx key) :
    tr k .empty Δ cx e = .ok ⟨.bool,t⟩ := GuardAt.term h layout

theorem Guard.translate {t} (h : Guard id cx key Δ d k e t) (layout : Layout s id cx key) :
    trAt (k+1) .empty Δ cx .bool e = .ok t := by
  rw [trAt.eq_def]
  change (do let v ← tr k .empty Δ cx e; v.at .bool "an expression") = _
  rw [h.term layout]
  rfl

inductive IntegerResult : Option Value → EvalRes → Prop
  | error : IntegerResult none .err
  | ok (n : Int) : IntegerResult (some (.scalar (.int n))) (.ok (.int n))

inductive BooleanResult : Option Value → EvalRes → Prop
  | error : BooleanResult none .err
  | ok (b : Bool) : BooleanResult (some (.scalar (.bool b))) (.ok (.bool b))

theorem checked_result (n : Int) : IntegerResult (checked n) (IntMode.checked64.chk n) := by
  unfold checked
  change IntegerResult _ (if i64 n then .ok (.int n) else .err)
  split <;> constructor

theorem IntegerResult.casesOf {v w} (h : IntegerResult v w) :
    (v = none ∧ w = .err) ∨ ∃ i, v = some (.scalar (.int i)) ∧ w = .ok (.int i) := by
  cases h with
  | error => exact .inl ⟨rfl,rfl⟩
  | ok i => exact .inr ⟨i,rfl,rfl⟩

/-- Inside a pure guard block a Boolean binding may shadow an action local.
Only the visible type at a name can be read. -/
structure ValuesAt (key : String) (cx : Cx) (Δ : TyEnv) (flags : List String)
    (ρ : Locals) (η : ValEnv) (parent : Option String := none) : Prop where
  self : ∃ n, ρ.lookup "self" = some (.state (row key n)) ∧ η "self" = some (.int n)
  names : ∀ x, cx.locals.lookup x = some (intTarget parent cx x) → Δ (intTarget parent cx x) = some .int →
    ∃ i, ρ.lookup x = some (.scalar (.int i)) ∧ η (intTarget parent cx x) = some (.int i)
  apart : ∀ y, cx.locals.lookup y = some (intTarget parent cx y) →
    ∀ x, y ≠ x → intTarget parent cx y ≠ cx.name x
  flagsOk : ∀ x ∈ flags, Δ (cx.name x) = some .bool →
    ∃ b, ρ.lookup x = some (.scalar (.bool b)) ∧ η (cx.name x) = some (.bool b)

theorem RelatedEnv.values (env : RelatedEnv key cx ρ η) (Δ : TyEnv) :
    ValuesAt key cx Δ [] ρ η :=
  ⟨env.self,fun x hit _ => env.names x hit,
   fun y _ x ne => by simp [intTarget,Cx.name,ne],fun _ h => by cases h⟩

inductive LocalPair : Ty → Scalar → Val → Prop
  | flag (b : Bool) : LocalPair .bool (.bool b) (.bool b)
  | num (i : Int) : LocalPair .int (.int i) (.int i)

theorem ValuesAt.extend {parent} (env : ValuesAt key cx Δ flags ρ η parent) {x : String} (fresh : x ≠ "self")
    {ty v w} (pair : LocalPair ty v w) :
    ValuesAt key (cx.bind x) (Δ.extend (cx.name x) ty) (x :: flags)
      ((x,.scalar v) :: ρ) (η.extend (cx.name x) w) parent := by
  constructor
  · have apart : "self" ≠ cx.name x := by
      intro same
      have dot : '.' ∈ "self".toList := by rw [same]; simp [Cx.name]
      exact (by decide : '.' ∉ "self".toList) dot
    obtain ⟨n,a,u⟩ := env.self
    exact ⟨n,by simp [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm fresh),a],by simp [ValEnv.extend,apart,u]⟩
  · intro y hit typed
    by_cases eq : y = x
    · subst y
      rw [intTarget_bind] at typed ⊢
      cases pair with
      | flag => simp [TyEnv.extend] at typed
      | num i => exact ⟨i,by simp,by simp [ValEnv.extend]⟩
    rw [intTarget_other parent cx eq] at hit typed ⊢
    have old : cx.locals.lookup y = some (intTarget parent cx y) := by
      simpa [Cx.bind,Cx.bindVar,List.lookup,beq_eq_false_iff_ne.mpr eq] using hit
    have apart := env.apart y old x eq
    simp only [TyEnv.extend,apart,↓reduceIte] at typed
    obtain ⟨i,h,u⟩ := env.names y old typed
    exact ⟨i,by simp [List.lookup,beq_eq_false_iff_ne.mpr eq,h],by simp [ValEnv.extend,apart,u]⟩
  · intro y hit z ne
    by_cases eq : y = x
    · subst y
      rw [intTarget_bind]
      simp [Cx.name,Cx.bind,Cx.bindVar,ne]
    rw [intTarget_other parent cx eq] at hit ⊢
    apply env.apart y _ z ne
    simpa [Cx.bind,Cx.bindVar,List.lookup,beq_eq_false_iff_ne.mpr eq] using hit
  · intro y live typed
    by_cases eq : y = x
    · subst y
      cases pair with
      | num => simp [TyEnv.extend,Cx.bind,Cx.bindVar,Cx.name] at typed
      | flag b => exact ⟨b,by simp,by simp [ValEnv.extend,Cx.name,Cx.bind,Cx.bindVar]⟩
    have apart : cx.name y ≠ cx.name x := by simp [Cx.name,eq]
    change Δ.extend _ _ (cx.name y) = _ at typed
    simp only [TyEnv.extend,apart,↓reduceIte] at typed
    obtain ⟨i,h,u⟩ := env.flagsOk y ((List.mem_cons.mp live).resolve_left eq) typed
    exact ⟨i,by simp [List.lookup,beq_eq_false_iff_ne.mpr eq,h],show η.extend _ _ (cx.name y) = _ by
      simp [ValEnv.extend,apart,u]⟩

theorem BooleanResult.casesOf {v w} (h : BooleanResult v w) :
    (v = none ∧ w = .err) ∨ ∃ i, v = some (.scalar (.bool i)) ∧ w = .ok (.bool i) := by
  cases h with
  | error => exact .inl ⟨rfl,rfl⟩
  | ok i => exact .inr ⟨i,rfl,rfl⟩

def ResultAt : Ty → Option Value → EvalRes → Prop
  | .int => IntegerResult
  | .bool => BooleanResult
  | _ => fun v w => v = none ∧ w = .err

private theorem failed (ty : Ty) : ResultAt ty none .err := by
  cases ty <;> first | exact IntegerResult.error | exact BooleanResult.error | exact ⟨rfl,rfl⟩

theorem ScalarAt.agrees {parent ty t} (h : ScopedScalar (intTarget parent) id key cx Δ flags ty d k e t) (s : Schema)
    (env : ValuesAt key cx Δ flags ρ η parent) (want : Option SortTy) :
    ResultAt ty (value s true d ρ want e) (evalM elabCfg .empty η t.e) := by
  induction h generalizing ρ η want with
  | lit v =>
    simp only [ResultAt] at *
    exact checked_result v
  | negative v fits =>
    simp only [ResultAt] at *
    have ok : checked v = some (.scalar (.int v)) := by simp [checked,fits]
    simp only [value,ok,Option.bind_eq_bind,Option.bind_some]
    have fit : inI64b v = true := fits
    unfold negIntLit
    split
    · exact checked_result (-v)
    · have operand := IntMode.chk_of elabCfg.ints (inI64b_iff.mp fit)
      have zero : elabCfg.ints.chk 0 = .ok (.int 0) := rfl
      simp only [Tm.sub, Tm.intLit, evalM, zero, operand, Int.zero_sub]
      exact checked_result (-v)
  | read x _ bound typed =>
    simp only [ResultAt] at *
    obtain ⟨i,a,b⟩ := env.names x.text bound typed
    simp [value,lookup,a,varTerm,evalM,b]
    exact .ok i
  | field x name =>
    simp only [ResultAt] at *
    obtain ⟨n,a,b⟩ := env.self
    subst key
    simp [value,a,row,List.lookup,varTerm,evalM,b]
    exact .ok n
  | @op cx Δ flags d k l r a b sp add _ _ _ _ il ir =>
    simp only [ResultAt] at *
    cases add <;>
      simp only [value, Tm.add, Tm.sub, Bool.false_eq_true, ↓reduceIte, evalM] <;>
      rcases (il env none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> first | exact .error | exact checked_result _

  | group _ _ _ ih => exact ih env want

  | flag =>
    simp only [ResultAt] at *
    exact .ok _
  | lt _ _ _ _ _ il ir =>
    simp only [ResultAt] at *
    simp only [value, Tm.lt, evalM]
    rcases (il env none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;>
      first | exact .error | exact .ok _

  | @conj cx Δ flags d k l r a b sp _ _ _ _ il ir =>
    simp only [ResultAt] at *
    specialize il env none
    specialize ir env (some .bool)
    simp only [value, Tm.and, evalM, show (_root_.Surface.BinaryOp.and == .eq) = false by rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    generalize value s true d ρ none l = x at il ⊢
    generalize evalM elabCfg .empty η a.e = y at il ⊢
    cases il with
    | error => exact .error
    | ok x =>
      cases x
      · exact .ok false
      · simp +decide [Value.sort]
        generalize value s true d ρ (some .bool) r = u at ir ⊢
        generalize evalM elabCfg .empty η b.e = v at ir ⊢
        cases ir <;> constructor

  | neg _ _ ih =>
    simp only [ResultAt] at *
    simp only [value,Tm.not,evalM]
    rcases (ih env (some .bool)).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      simp [h,u] <;> constructor
  | @equal cx Δ flags d k l r a b _ _ _ _ _ il ir =>
    simp only [ResultAt] at *
    simp only [value,Tm.eq,evalM]
    generalize (if _root_.Surface.BinaryOp.eq == .eq && needsContext d l && !needsContext d r then
      (expr s true d (ρ.map fun (x,v) => (x,v.sort)) false none r).map Typed.ty else none) = hint
    rcases (il env hint).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir env (some .bool)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> constructor
  | @intEq cx Δ flags d k l r a b _ _ _ _ _ il ir =>
    simp only [ResultAt] at *
    simp only [value,Tm.eq,evalM]
    generalize (if _root_.Surface.BinaryOp.eq == .eq && needsContext d l && !needsContext d r then
      (expr s true d (ρ.map fun (x,v) => (x,v.sort)) false none r).map Typed.ty else none) = hint
    rcases (il env hint).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> constructor

  | flagRead x live _ _ typed =>
    simp only [ResultAt] at *
    obtain ⟨b,h,u⟩ := env.flagsOk x.text live typed
    simp [value,lookup,evalM,h,u]
    exact .ok b
  | @bindFlag cx Δ flags ty d k v t ss e x r p pat stmt inner outer ann name fresh label _ _ _ il ir =>
    simp only [ResultAt] at il
    have declared : ann.mapM (s.resolve true) = some (ann.map fun _ => .bool) := by
      cases ann with
      | none => rfl
      | some a =>
        have ty : typeName a = some "Bool" := beq_iff_eq.mp label
        simp [Option.mapM,Schema.resolve,ty]
    rw [value]
    simp only [pureBlock,List.foldlM_cons,bindLocal,name,declared,Option.bind_eq_bind,
      Option.bind_some,pure,Tm.letIn,Pipeline.SymEval.evalM_letIn]
    rcases (il env (ann.map fun _ => .bool)).casesOf with ⟨h,u⟩ | ⟨b,h,u⟩
    · simp only [h,u,Option.bind_none,Pipeline.SymEval.bindR]
      exact failed _
    · simp only [h,u,Option.bind_some,Pipeline.SymEval.bindR]
      exact ir (env.extend fresh (.flag b)) want

  | @bindInt cx Δ flags ty d k v t ss e x r p pat stmt inner outer ann name fresh label _ _ _ il ir =>
    simp only [ResultAt] at il
    have declared : ann.mapM (s.resolve true) = some (ann.map fun _ => .int) := by
      cases ann with
      | none => rfl
      | some a =>
        have ty : typeName a = some "Int" := beq_iff_eq.mp label
        simp [Option.mapM,Schema.resolve,ty]
    rw [value]
    simp only [pureBlock,List.foldlM_cons,bindLocal,name,declared,Option.bind_eq_bind,
      Option.bind_some,pure,Tm.letIn,Pipeline.SymEval.evalM_letIn]
    rcases (il env (ann.map fun _ => .int)).casesOf with ⟨h,u⟩ | ⟨b,h,u⟩
    · simp only [h,u,Option.bind_none,Pipeline.SymEval.bindR]
      exact failed _
    · simp only [h,u,Option.bind_some,Pipeline.SymEval.bindR]
      exact ir (env.extend fresh (.num b)) want

theorem Number.evaluate {t} (h : Number id cx key Δ d k e t) (s : Schema) (env : RelatedEnv key cx ρ η)
    (want : Option SortTy) :
    IntegerResult (value s true d ρ want e)
      (evalM elabCfg .empty η t.e) := by
  exact ScalarAt.agrees (parent := none) h s (env.values Δ) want

theorem GuardAt.evaluate {parent t} (h : ScopedScalar (intTarget parent) id key cx Δ flags .bool d k e t)
    (s : Schema) (env : ValuesAt key cx Δ flags ρ η parent) (want : Option SortTy) :
    BooleanResult (value s true d ρ want e)
      (evalM elabCfg .empty η t.e) := by
  exact ScalarAt.agrees h s env want

theorem Guard.evaluate {t} (h : Guard id cx key Δ d k e t) (s : Schema) (env : RelatedEnv key cx ρ η) :
    BooleanResult (value s true d ρ (some .bool) e)
      (evalM elabCfg .empty η t.e) := by
  exact GuardAt.evaluate (parent := none) h s (env.values Δ) (some .bool)

end Pipeline.Surface.Tr.Fragment.Preservation
