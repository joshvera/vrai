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

/-- Flattened sums can omit an intermediate span. Numeric dispatch only
inspects whether the span selects a bit vector. Projection still needs
the actual state type at the receiver. -/
inductive Number (id : Nat) (cx : Cx) (key : String) (Δ : TyEnv) :
    Nat → Nat → SExpr → Tm .empty Δ .int → Prop
  | lit {d k sp} (n : Int) (plain : bvAt cx sp = none) :
      Number id cx key Δ (d+1) (k+1) (.mk (.int n) sp) (Tm.intLit n)
  | negative {d k p sp} (n : Int) (fits : i64 n = true) (plain : bvAt cx sp = none) :
      Number id cx key Δ (d+2) (k+1) (.mk (.unary .neg (.mk (.int n) p)) sp) (Tm.intLit (-n))
  | read {d k p sp} (x : Ident)
      (hit : cx.resAtRec cx.unit p = some (.local_ x.text))
      (bound : cx.locals.lookup x.text = some (cx.name x.text))
      (typed : Δ (cx.name x.text) = some .int) :
      Number id cx key Δ (d+1) (k+2) (.mk (.path ⟨[x],p⟩) sp)
        (varTerm typed)
  | field {d k base sp} (x : Ident) (name : x.text = key)
      (slot : Δ "self" = some .int) (hit : cx.tyAtRec cx.unit base = some (.def_ id)) :
      Number id cx key Δ (d+2) (k+3) (.mk (.field (.mk .selfValue base) x) sp) (varTerm slot)
  | op {d k l r a b} (sp : Span) (add : Bool)
      (left : Number id cx key Δ d k l a) (right : Number id cx key Δ d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Number id cx key Δ (d+1) (k+3) (.mk (.binary (if add then .add else .sub) l r) sp)
        (if add then Tm.add a b else Tm.sub a b)

  | group {d k e t} (sp inner : Span) (arg : Number id cx key Δ d k e t) :
      Number id cx key Δ (d+1) (k+2) (.mk (.block (.mk [] e inner)) sp) t

private def flagTerm {Δ : TyEnv} (x : String) (t : Tm .empty Δ .bool) : Tm .empty Δ .bool :=
  Tm.letIn x t ⟨.var x,.var (by simp [TyEnv.extend])⟩

def noteFlag (cx : Cx) (p : Span) : Option _root_.Surface.TypeExpr → E Check.Ty
  | none => .ok .bool
  | some ann => cx.letAnnotation ann p

inductive Guard (id : Nat) (cx : Cx) (key : String) (Δ : TyEnv) :
    Nat → Nat → SExpr → Tm .empty Δ .bool → Prop
  | lit {d k} (sp : Span) (b : Bool) :
      Guard id cx key Δ (d+1) (k+1) (.mk (.bool b) sp) (Tm.boolLit b)
  | lt {d k l r a b} (sp : Span)
      (left : Number id cx key Δ d k l a) (right : Number id cx key Δ d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Guard id cx key Δ (d+1) (k+3) (.mk (.binary .lt l r) sp) (Tm.lt a b)

  | conj {d k l r a b} (sp : Span)
      (left : Guard id cx key Δ d k l a) (right : Guard id cx key Δ d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Guard id cx key Δ (d+1) (k+3) (.mk (.binary .and l r) sp) (Tm.and a b)

  | group {d k e t} (sp inner : Span) (arg : Guard id cx key Δ d k e t) :
      Guard id cx key Δ (d+1) (k+2) (.mk (.block (.mk [] e inner)) sp) t
  | neg {d k e t} (sp : Span) (arg : Guard id cx key Δ d k e t) :
      Guard id cx key Δ (d+1) (k+2) (.mk (.unary .not e) sp) (Tm.not t)
  | equal {d k l r a b} (sp : Span)
      (left : Guard id cx key Δ d (k+1) l a) (right : Guard id cx key Δ d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Guard id cx key Δ (d+1) (k+3) (.mk (.binary .eq l r) sp) (Tm.eq a b)
  | intEq {d k l r a b} (sp : Span)
      (left : Number id cx key Δ d (k+1) l a) (right : Number id cx key Δ d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Guard id cx key Δ (d+1) (k+3) (.mk (.binary .eq l r) sp) (Tm.eq a b)

  | localFlag {d k} {v : SExpr} {t} {x y : Ident}
      {p pat stmt q useSp inner outer : Span} {ann : Option _root_.Surface.TypeExpr}
      (name : one ⟨[x],p⟩ = some x.text) (same : y.text = x.text)
      (label : ann.all (fun a => typeName a == some "Bool") = true)
      (note : noteFlag cx v.sp ann = .ok .bool)
      (hit : cx.resAtRec cx.unit q = some (.local_ x.text))
      (init : Guard id cx key Δ (d+1) (k+2) v t) :
      Guard id cx key Δ (d+2) (k+5) (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) ann v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) (flagTerm (cx.name x.text) t)

variable {Δ : TyEnv} {ρ : Locals} {η : ValEnv} {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {e : SExpr}

private theorem variable_ok {x : String} (slot : Δ x = some .int) :
    Tm.var (Φ := .empty) (Γ := Δ) x = .ok ⟨.int,⟨.var x, .var slot⟩⟩ := by
  unfold Tm.var
  split <;> rename_i he <;> rw [slot] at he
  · cases he; rfl
  · contradiction

theorem Number.translate {t} (h : Number id cx key Δ d k e t) (layout : Layout s id cx key)
    (extra : Nat) :
    tr (extra+k) .empty Δ cx e = .ok ⟨.int,t⟩ := by
  have no := layout.target.plain
  induction h generalizing extra with
  | lit n plain | negative n _ plain =>
    rw [← Nat.add_assoc, tr, no.want]
    simp only [plain]
    rfl
  | @read d k p sp x hit bound typed =>
    have resolved : cx.res p = .ok (.local_ x.text) := by rw [Cx.res, hit]; rfl
    rw [← Nat.add_assoc, tr, no.want]
    simp only [trPath, Bind.bind, Except.bind, resolved, bound]
    exact variable_ok typed
  | @field d k base sp x name slot hit =>
    apply project_field (extra+k+1) sp (e := .mk .selfValue base) layout.target name hit
    rw [tr, no.want]
    simp only [layout.self]
    exact variable_ok slot
  | @op d k l r a b sp add _ _ vl vr il ir =>
    rw [Nat.add_assoc .. |>.symm, tr, no.want]
    change trBinary (extra+k+2) .empty Δ cx _ l r = _
    have more := il (extra+1)
    rw [Nat.add_right_comm] at more
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [trBinary] <;>
      simp only [vl, vr, more, at_int _ (il extra), at_int _ (ir extra)] <;> rfl

  | group _ _ _ ih =>
    rw [← Nat.add_assoc, tr, no.want]
    simp only [trBlock,ih extra]

theorem Number.term {t} (h : Number id cx key Δ d k e t) (layout : Layout s id cx key) :
    tr k .empty Δ cx e = .ok ⟨.int,t⟩ := by
  simpa only [Nat.zero_add] using h.translate layout 0

private theorem flagRead {q useSp} (x : String) (y : Ident)
    (hit : cx.resAtRec cx.unit q = some (.local_ x)) (plain : NamedLt.Plain cx.st) :
    tr (k+2) .empty (Δ.extend (cx.name x) .bool) (cx.bind x) (.mk (.path ⟨[y],q⟩) useSp) =
      .ok ⟨.bool,⟨.var (cx.name x),.var (by simp [TyEnv.extend])⟩⟩ := by
  have no : NamedLt.Plain (cx.bind x).st := plain
  have res : (cx.bind x).res q = .ok (.local_ x) := by
    change cx.res q = _
    rw [Cx.res,hit]; rfl
  have bound : (cx.bind x).locals.lookup x = some (cx.name x) := by
    simp [Cx.bind,Cx.bindVar]
  rw [tr,no.want]
  simp only [trPath,Bind.bind,Except.bind,res,bound]
  have found : Δ.extend (cx.name x) .bool (cx.name x) = some .bool := by simp [TyEnv.extend]
  unfold Tm.var
  split <;> rename_i he <;> rw [found] at he
  · cases he; rfl
  · contradiction

private theorem flagTr {x y : Ident} {p pat stmt q useSp inner outer : Span} {ann t} {v : SExpr}
    (note : noteFlag cx v.sp ann = .ok .bool)
    (hit : cx.resAtRec cx.unit q = some (.local_ x.text))
    (init : tr (k+2) .empty Δ cx v = .ok ⟨.bool,t⟩) (layout : Layout s id cx key) :
    tr (k+5) .empty Δ cx (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) ann v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) =
      .ok ⟨.bool,flagTerm (cx.name x.text) t⟩ := by
  have arg : trLetValue (k+3) .empty Δ cx ann v = .ok ⟨.bool,t⟩ := by
    cases ann with
    | none => rw [trLetValue] <;> simp [init]
    | some a =>
      rw [trLetValue]
      simp only [noteFlag] at note
      simp [note,init] <;> rfl
  have tail : trBlock (k+3) .empty (Δ.extend (cx.name x.text) .bool) (cx.bind x.text)
      [] (.mk (.path ⟨[y],q⟩) useSp) =
      .ok ⟨.bool,⟨.var (cx.name x.text),.var (by simp [TyEnv.extend])⟩⟩ := by
    rw [trBlock.eq_def]
    exact flagRead x.text y hit layout.target.plain
  rw [tr,layout.target.plain.want]
  change trBlock (k+4) .empty Δ cx _ _ = _
  rw [trBlock.eq_def]
  simp only [arg,Bind.bind,Except.bind,tail]
  rfl

theorem Guard.term {t} (h : Guard id cx key Δ d k e t) (layout : Layout s id cx key) :
    tr k .empty Δ cx e = .ok ⟨.bool,t⟩ := by
  have no := layout.target.plain
  induction h with
  | lit => rw [tr, no.want]; rfl
  | @lt d k l r a b sp left right vl vr =>
    rw [tr, no.want]
    change trBinary (k+2) .empty Δ cx .lt l r = _
    rw [trBinary]
    simp only [vl, vr, at_int k (left.term layout), at_int k (right.term layout)]
    rfl

  | @conj d k l r a b sp _ _ vl vr il ir =>
    rw [tr, no.want]
    change trBinary (k+2) .empty Δ cx .and l r = _
    rw [trBinary]
    simp only [vl, vr, trAt.eq_def, il, ir]
    rfl

  | group _ _ _ ih =>
    rw [tr,no.want]
    simp only [trBlock,ih]
  | neg _ _ ih =>
    rw [tr,no.want]
    simp only [trAt.eq_def,ih]; rfl
  | @equal d k l r a b sp _ _ vl vr il ir =>
    rw [tr,no.want]
    change trBinary (k+2) .empty Δ cx .eq l r = _
    rw [trBinary]
    simp only [vl,vr,il,Bind.bind,Except.bind,trAt.eq_def,ir]
    rfl
  | @intEq d k l r a b sp left right vl vr =>
    rw [tr,no.want]
    change trBinary (k+2) .empty Δ cx .eq l r = _
    rw [trBinary]
    simp only [vl,vr,left.term layout,Bind.bind,Except.bind,at_int k (right.term layout)]
    rfl

  | localFlag _ _ _ note hit _ ih => exact flagTr note hit ih layout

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

theorem Number.evaluate {t} (h : Number id cx key Δ d k e t) (s : Schema) (env : RelatedEnv key cx ρ η)
    (want : Option SortTy) :
    IntegerResult (value s true d ρ want e)
      (evalM elabCfg .empty η t.e) := by
  induction h generalizing want with
  | lit v => exact checked_result v
  | negative v fits =>
    -- The source checks the operand before negating. Translation folds
    -- the literal, so the independent operand bound is essential.
    have ok : checked v = some (.scalar (.int v)) := by simp [checked,fits]
    simp only [value,ok,Option.bind_eq_bind,Option.bind_some]
    exact checked_result (-v)
  | read x _ bound =>
    obtain ⟨i,a,b⟩ := env.names x.text bound
    simp [value,lookup,a,varTerm,evalM,b]
    exact .ok i
  | field x name =>
    obtain ⟨n,a,b⟩ := env.self
    subst key
    simp [value,a,row,List.lookup,varTerm,evalM,b]
    exact .ok n
  | @op d k l r a b sp add _ _ _ _ il ir =>
    cases add <;>
      simp only [value, Tm.add, Tm.sub, Bool.false_eq_true, ↓reduceIte, evalM] <;>
      rcases (il none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> first | exact .error | exact checked_result _

  | group _ _ _ ih => exact ih want

theorem BooleanResult.casesOf {v w} (h : BooleanResult v w) :
    (v = none ∧ w = .err) ∨ ∃ i, v = some (.scalar (.bool i)) ∧ w = .ok (.bool i) := by
  cases h with
  | error => exact .inl ⟨rfl,rfl⟩
  | ok i => exact .inr ⟨i,rfl,rfl⟩

private theorem flagEval {x y : Ident} {p pat stmt q useSp inner outer : Span}
    {ann : Option _root_.Surface.TypeExpr} {want : Option SortTy} {v : SExpr} {ρ : Locals}
    (name : one ⟨[x],p⟩ = some x.text) (same : y.text = x.text)
    (label : ann.all (fun a => typeName a == some "Bool") = true) :
    value s true (d+2) ρ want (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) ann v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) =
      value s true (d+1) ρ (ann.map fun _ => .bool) v := by
  have declared : ann.mapM (s.resolve true) = some (ann.map fun _ => .bool) := by
    cases ann with
    | none => rfl
    | some a =>
      have ty : typeName a = some "Bool" := beq_iff_eq.mp label
      simp [Option.mapM,Schema.resolve,ty]
  rw [value]
  simp only [pureBlock,List.foldlM_cons,List.foldlM_nil,bindLocal,name,declared,
    Option.bind_eq_bind,Option.bind_some,pure]
  cases value s true (d+1) ρ (ann.map fun _ => .bool) v <;> simp [value,lookup,same]

private theorem flagTarget (x : String) (t : Tm .empty Δ .bool) (η : ValEnv) :
    evalM elabCfg .empty η (flagTerm x t).e = evalM elabCfg .empty η t.e := by
  change evalM elabCfg .empty η (.letIn x t.e (.var x)) = _
  rw [Pipeline.SymEval.evalM_letIn]
  cases evalM elabCfg .empty η t.e <;>
    simp [Pipeline.SymEval.bindR,Pipeline.SymEval.evalM_var,ValEnv.extend,Pipeline.SymEval.ofOpt]

theorem Guard.evaluate {t} (h : Guard id cx key Δ d k e t) (s : Schema) (env : RelatedEnv key cx ρ η) :
    BooleanResult (value s true d ρ (some .bool) e)
      (evalM elabCfg .empty η t.e) := by
  generalize some SortTy.bool = want
  induction h generalizing want with
  | lit => exact .ok _
  | lt _ left right =>
    simp only [value, Tm.lt, evalM]
    rcases (left.evaluate s env none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (right.evaluate s env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;>
      first | exact .error | exact .ok _

  | @conj d k l r a b sp _ _ _ _ il ir =>
    specialize il none
    specialize ir (some .bool)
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

  | group _ _ _ ih => exact ih want
  | neg _ _ ih =>
    simp only [value,Tm.not,evalM]
    rcases (ih (some .bool)).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      simp [h,u] <;> constructor
  | @equal d k l r a b _ _ _ _ _ il ir =>
    simp only [value,Tm.eq,evalM]
    generalize (if _root_.Surface.BinaryOp.eq == .eq && needsContext d l && !needsContext d r then
      (expr s true d (ρ.map fun (x,v) => (x,v.sort)) false none r).map Typed.ty else none) = hint
    rcases (il hint).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir (some .bool)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> constructor
  | @intEq d k l r a b _ left right _ _ =>
    simp only [value,Tm.eq,evalM]
    generalize (if _root_.Surface.BinaryOp.eq == .eq && needsContext d l && !needsContext d r then
      (expr s true d (ρ.map fun (x,v) => (x,v.sort)) false none r).map Typed.ty else none) = hint
    rcases (left.evaluate s env hint).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (right.evaluate s env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> constructor

  | localFlag name same label _ _ _ ih =>
    rw [flagEval name same label,flagTarget]
    exact ih _

end Pipeline.Surface.Tr.Fragment.Preservation
