import Pipeline.Surface.Tr.Whole.Records.BodyLayoutTerms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan

/-! F0019, #440. Translate explicit fields in declaration order using
the checks and budgets at their written positions. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned AtTypeScan ScanCx)
open BodyLimits.Failure (visit immediate destination)
open ValueScan (scanCx)
open Families.Records (Entries Layout)

variable {st a b m mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {d fuel id n depth k : Nat} {p : _root_.Surface.Path} {args : List _root_.Surface.TypeExpr} {s : Span}
  {gs : Entries} {fs : List Check.Field} {base : Option SExpr}
  {f g : Check.Field} {x : Ident} {e : SExpr}

/-- The requested declaration is f. The checker used g, the first
declaration bearing that name. Retain the prefix and suffix states
even when several fields have the same expression. -/
structure ExplicitSite (d depth k : Nat) (c : Cx) (a m : St)
    (fs : List Check.Field) (gs : Entries) (f g : Check.Field) (x : Ident) (e : SExpr) : Prop where
  member : f ∈ fs
  found : gs.find? (·.1.text == f.name) = some (x,some e)
  decl : fs.find? (·.name == f.name) = some g
  checked : ∃ pre rest u v val, gs = pre ++ (x,some e)::rest ∧ RowChecks d fs a pre u ∧
    (Check.exprAt d e (some g.ty)).run u = .ok (val,v) ∧ RowChecks d fs v rest m
  passed : ∃ sc : ScanCx, sc.toCx = scanCx c ∧
    (∀ i j job, visit i sc j job = .ok () → Scanned i (scanCx c) j job) ∧
    destination depth sc k g.ty e = .ok ()

/-- Reopen the written occurrence, including any earlier shorthand
checks and generic instantiation. Its expectation comes from the
checker's actual lookup, even if the requested declaration differs. -/
theorem ExplicitSite.indexed (site : ExplicitSite d depth k c a m fs gs f g x e)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid) :
    ∃ u val v, WrittenField d b p args gs base s w u x e g ∧ BodyStmt.Frame u Γ c ∧
      (Check.exprAt d e (some g.ty)).run u = .ok (val,v) := by
  obtain ⟨pre,rest,u,v,val,pos,earlier,expr,later⟩ := site.checked
  have found := List.find?_some site.found
  have key : x.text = f.name := eq_of_beq found
  refine ⟨u,val,v,.atEntry here.body ty route pos earlier (by rw [key]; exact site.decl)
    expr later,?_,expr⟩
  obtain ⟨body,within⟩ := earlier.scope (fieldScopes d pre)
  obtain ⟨preRow,same,caller⟩ := route.before
  have stable := body.trans same
  have effect := preRow.trans earlier.progress
  have lexical : BodyStmt.Guard.Lexical b u :=
    ⟨within.trans caller,effect.cur,effect.record,by rw [stable],by rw [stable],by rw [stable]⟩
  exact lexical.frame here.frame

theorem ExplicitSite.value (site : ExplicitSite d depth k c a m fs gs f g x e)
    (regular : immediate c e = false) :
    ∃ j, k = j+2 ∧ Scanned depth (scanCx c) j (.value e) := by
  obtain ⟨sc,same,child,dest⟩ := site.passed
  obtain ⟨j,eq,passed⟩ := destinationValue dest (by rw [same]; exact regular)
  exact ⟨j,eq,child _ _ _ passed⟩

def AllExplicit (gs : Entries) : Prop := ∀ x, (x,none) ∉ gs

def ExplicitChildren (d depth k : Nat) (c : Cx) (a m : St) (fs : List Check.Field)
    (gs : Entries) (P : Check.Field → Check.Field → Ty → SExpr → Prop) : Prop :=
  ∀ {f g x e τ}, ExplicitSite d depth k c a m fs gs f g x e → c.lay f.ty = .ok τ → P f g τ e

def Destination (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (f _ : Check.Field) (τ : Ty) (e : SExpr) : Prop :=
  ∃ term, trDest k Φ Γ c f.ty τ e = .ok term

/-- The shared row builder can now consume fields in declaration order.
Only a written value needs a translation from the caller. -/
theorem RecordScan.explicitFields (scan : RecordScan depth k c fs gs base)
    (rows : RowChecks d fs a gs m) (finish : RowFinish d id fs gs m base mid)
    (explicit : AllExplicit gs)
    (children : ExplicitChildren d depth k c a m fs gs (Destination Φ Γ c k)) :
    BodyExpr.FieldChildren Φ Γ c k fs gs base.isSome := by
  intro f mem τ lay
  cases found : gs.find? (·.1.text == f.name) with
  | none =>
    obtain ⟨_,_,eq,_⟩ := scan.inherited finish mem found
    rw [eq]; rfl
  | some pair =>
    obtain ⟨x,_ | e⟩ := pair
    · exact False.elim (explicit x (List.mem_of_find?_eq_some found))
    obtain ⟨pre,rest,u,v,g,sc,pos,first,decl,check,last,same,child,dest⟩ :=
      scan.written (f := f) rows found
    cases check with
    | explicit run =>
      exact children (f := f) (g := g) (x := x) (e := e)
        ⟨mem,found,decl,⟨pre,rest,u,v,_,pos,first,run,last⟩,sc,same,child,dest⟩ lay

private theorem boolField {t : Check.Ty} (ok : Check.compatible .bool t = true) :
    t = .bool := by
  rw [Check.compatible.eq_def] at ok
  split at ok
  · exact (eq_of_beq (by assumption : (Check.Ty.bool == t) = true)).symm
  cases t <;> contradiction

/-- An unconverted Boolean field consumes its own expression check.
A duplicate declaration with a different type still needs a proof. -/
theorem ExplicitSite.boolean {v : Bool}
    (site : ExplicitSite d depth k c a m fs gs f g x (.mk (.bool v) s))
    (layout : c.lay f.ty = .ok τ)
    (same : f.ty = g.ty) (plain : c.wantAtRec c.unit s = none) :
    Destination Φ Γ c k f g τ (.mk (.bool v) s) := by
  obtain ⟨_,_,_,_,_,_,_,run,_⟩ := site.checked
  obtain ⟨i,raw,_,_,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨j,rfl,scan⟩ := site.value (by
    simp only [immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨_,ty,term⟩ := BodyExpr.checkedBool (Φ := Φ) (Γ := Γ) (k := l) body plain
    have ok := trace.accepts _ rfl
    rw [ty] at ok
    have dest := same.trans (boolField ok)
    rw [dest] at layout
    change Except.ok (ε := String) Ty.bool = .ok τ at layout
    cases layout
    unfold Destination
    rw [dest]
    exact fieldDestination rfl (.inr rfl)
      (BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) ⟨_,term⟩)

private theorem firstDeclaration (unique : (fs.map (·.name)).Nodup)
    (mem : f ∈ fs) : fs.find? (·.name == f.name) = some f := by
  induction fs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    have diff : head.name ≠ f.name := fun eq =>
      fresh (List.mem_map.mpr ⟨f,later,eq.symm⟩)
    simp [diff,ih rest later]

theorem ExplicitSite.sameDeclaration (site : ExplicitSite d depth k c a m fs gs f g x e)
    (unique : (fs.map (·.name)).Nodup) : f = g :=
  Option.some.inj ((firstDeclaration unique site.member).symm.trans site.decl)

private theorem sameBits {t : Check.Ty} {sign width}
    (ok : Check.compatible (.bv sign width) t = true ∨
      Check.compatible t (.bv sign width) = true) : t = .bv sign width := by
  cases ok with
  | inl left =>
    rw [Check.compatible.eq_def] at left
    split at left
    · exact (eq_of_beq (by assumption : (Check.Ty.bv sign width == t) = true)).symm
    cases t <;> contradiction
  | inr right =>
    rw [Check.compatible.eq_def] at right
    split at right
    · exact eq_of_beq (by assumption)
    cases t <;> contradiction

/-- An immediate scan reads a bitvector recording. Both the raw and
coerced checker values must agree with it, so the selected declaration
has exactly the recorded signedness and width. -/
theorem ExplicitSite.immediateType (site : ExplicitSite d depth k c a m fs gs f g x e)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid)
    (imm : immediate c e = true) :
    ∃ sign width, g.ty = .bv sign width ∧ c.tyAtRec c.unit e.sp = some g.ty := by
  obtain ⟨u,val,v,field,frame,run⟩ := site.indexed here ty route
  obtain ⟨t,read,compat,_⟩ := BodyStmt.TypeWrite.agreement run frame.recording
    (here.path.writtenSurvives selected field run)
  have bits : ∃ sign width, t = .bv sign width := by
    simp only [immediate,BodyLimits.typed,read] at imm
    cases t <;> first | exact ⟨_,_,rfl⟩ | contradiction
  obtain ⟨sign,width,rfl⟩ := bits
  have resultTy := sameBits (.inl compat)
  obtain ⟨i,r,q,_,trace⟩ := BodyExpr.traceExpr run
  have accept := trace.accepts g.ty rfl
  have coerced := BodyStmt.TypeWrite.coerced accept
  rw [trace.resultEq] at resultTy
  change (Check.coerce r g.ty).ty = .bv sign width at resultTy
  rw [resultTy] at coerced
  rw [sameBits (.inr coerced)] at accept
  exact ⟨_,_,sameBits (.inl accept),by rw [sameBits (.inl accept),read]⟩

/-- Without a recorded coercion the translator reads the original
type and performs the nested Nat check itself. The written slot
supplies this read even when the child is a leaf. -/
theorem ExplicitSite.nestedScan (site : ExplicitSite d depth k c a m fs gs f g x e)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid)
    (nested : natNested g.ty = true) (plain : c.wantAtRec c.unit e.sp = none) :
    ∃ src j, c.tyAtRec c.unit e.sp = some src ∧
      BodyLimits.conversion (scanCx c) e.sp 64 src g.ty = .ok () ∧
      k = j+2 ∧ Scanned depth (scanCx c) j (.value e) := by
  have regular : immediate c e = false := by
    cases imm : immediate c e with
    | false => rfl
    | true =>
      obtain ⟨_,_,bits,_⟩ := site.immediateType here selected ty route imm
      rw [bits] at nested
      contradiction
  obtain ⟨j,eq,scan⟩ := site.value regular
  obtain ⟨u,val,v,field,frame,run⟩ := site.indexed here ty route
  obtain ⟨src,read,_,_⟩ := BodyStmt.TypeWrite.agreement run frame.recording
    (here.path.writtenSurvives selected field run)
  refine ⟨src,j,read,?_,eq,scan⟩
  obtain ⟨sc,same,_,passed⟩ := site.passed
  have noWant : (sc.wantAtRec sc.unit e.sp).isNone = true := by
    rw [same]; exact congrArg Option.isNone plain
  have typed : BodyLimits.typed sc e.sp = some src := by rw [same]; exact read
  simp only [BodyLimits.Failure.destinationRun,nested,noWant,typed,
    Bool.and_self,↓reduceIte] at passed
  obtain ⟨⟨⟩,ok,_⟩ := BodyLimits.splitRun passed
  rw [same] at ok
  exact ok

private theorem validImmediate (site : ExplicitSite d depth k c a m fs gs f g x e)
    (imm : immediate c e = true) : BodyLimits.validLiteral c e.sp e.k = true := by
  obtain ⟨sc,same,_,dest⟩ := site.passed
  have pass := destinationExpected dest
  cases cost : k-1 with
  | zero =>
    obtain ⟨_,spent⟩ := BodyLimits.Failure.expectedZero (d := depth) (c := sc) (e := e)
    rw [cost,spent] at pass
    contradiction
  | succ j =>
    have hit : immediate sc e = true := by rw [same]; exact imm
    rw [cost,BodyLimits.Failure.expectedSucc,ite_eq_left hit] at pass
    obtain ⟨_,_,lit⟩ := BodyLimits.splitRun pass
    change BodyLimits.literalCheck sc e.sp e.k = .ok () at lit
    rw [same] at lit
    change BodyLimits.literalCheck c e.sp e.k = .ok () at lit
    cases valid : BodyLimits.validLiteral c e.sp e.k
    · rw [BodyLimits.literalCheck,valid] at lit
      contradiction
    · rfl

def DirectBits (f : Check.Field) (τ : Ty) (e : SExpr) : Prop :=
  (∃ sign width, f.ty = .bv sign width) ∧ BodyExpr.BVLiteral τ e ∧ BodyExpr.FitsLiteral τ e

theorem DirectBits.ofImmediate {sign width}
    (site : ExplicitSite d depth k c a m fs gs f g x e)
    (ty : f.ty = .bv sign width) (layout : c.lay f.ty = .ok τ)
    (read : c.tyAtRec c.unit e.sp = some f.ty)
    (imm : immediate c e = true) : DirectBits f τ e := by
  have lay : Front.lay c.st Front.layDepth f.ty = some τ := by
    rw [Cx.lay] at layout
    split at layout <;> cases layout
    assumption
  have numeric : (c.tyAtRec c.unit e.sp >>= Front.lay c.st Front.layDepth) = some τ := by
    rw [read]; exact lay
  obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout lay ty
  have valid := validImmediate site imm
  refine ⟨⟨_,_,ty⟩,?_⟩
  cases e with
  | mk kind sp =>
    simp only [immediate,_root_.Surface.Expr.k] at imm
    split at imm <;> first | contradiction | refine ⟨.pos,?_⟩ | refine ⟨.neg,?_⟩
    all_goals
      simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,
        _root_.Surface.Expr.k,numeric,Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] at valid
      exact valid

/-- With a bitvector destination the expected-type translator can
build either literal form even when no value budget remains. -/
theorem ExplicitSite.bits (site : ExplicitSite d depth k c a m fs gs f g x e)
    (bits : DirectBits f τ e) : Destination Φ Γ c k f g τ e := by
  obtain ⟨⟨sign,width,ty⟩,literal,fits⟩ := bits
  obtain ⟨sc,_,_,dest⟩ := site.passed
  have pass := destinationExpected dest
  have room : k-1 ≠ 0 := by
    intro short
    obtain ⟨_,spent⟩ := BodyLimits.Failure.expectedZero (d := depth) (c := sc) (e := e)
    rw [short,spent] at pass
    contradiction
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨term,run⟩ := literal.argument (n := j) (Φ := Φ) (Γ := Γ) (cx := c) fits
  unfold Destination
  refine ⟨term,?_⟩
  rw [trDest,ty]
  cases c.wantAtRec c.unit e.sp <;> simp [natNested,mentionsNat,natDest,run,
    Bind.bind,Except.bind,pure,Except.pure]

/-- An immediate bitvector literal bypasses value translation. A
nested Nat conversion without a recording also needs the destination
branch. Ordinary values use only the smaller value obligation. -/
def PendingField (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (depth k : Nat)
    (f g : Check.Field) (τ : Ty) (e : SExpr) : Prop :=
  (∀ v s, e = .mk (.bool v) s → c.wantAtRec c.unit s = none → f.ty ≠ g.ty) →
  ¬ DirectBits f τ e →
  if immediate c e || (natNested f.ty && (c.wantAtRec c.unit e.sp).isNone) then
    Destination Φ Γ c k f g τ e
  else
    ∀ j, k = j+2 → Scanned depth (scanCx c) j (.value e) → BodyExpr.Ready j Φ Γ c e τ

theorem closeExplicit
    (other : ExplicitChildren d depth k c a m fs gs (PendingField Φ Γ c depth k)) :
    ExplicitChildren d depth k c a m fs gs (Destination Φ Γ c k) := by
  intro f g x e τ site layout
  by_cases leaf : ∃ v s, e = .mk (.bool v) s ∧ c.wantAtRec c.unit s = none ∧ f.ty = g.ty
  · obtain ⟨v,s,rfl,plain,same⟩ := leaf
    exact site.boolean layout same plain
  by_cases bits : DirectBits f τ e
  · exact site.bits bits
  have todo := other site layout (fun v s eq plain same => leaf ⟨v,s,eq,plain,same⟩) bits
  split at todo
  · exact todo
  rename_i ordinary
  have regular : immediate c e = false := by
    cases h : immediate c e
    · rfl
    · simp [h] at ordinary
  have direct : c.wantAtRec c.unit e.sp ≠ none ∨ natNested f.ty = false := by
    by_cases plain : c.wantAtRec c.unit e.sp = none
    · right
      simpa [plain,regular] using ordinary
    · exact .inl plain
  obtain ⟨j,rfl,scan⟩ := site.value regular
  exact fieldDestination layout direct (todo j rfl scan)

def BooleanFields (c : Cx) (gs : Entries) : Prop :=
  ∀ x rhs, (x,rhs) ∈ gs → ∃ v s, rhs = some (.mk (.bool v) s) ∧ c.wantAtRec c.unit s = none

theorem BooleanFields.explicit (values : BooleanFields c gs) : AllExplicit gs := by
  intro x mem
  obtain ⟨_,_,bad,_⟩ := values x none mem
  contradiction

/-- No field child remains for an arbitrary list of unconverted
Booleans when the two name lookups select the same declaration. -/
theorem BooleanFields.children (values : BooleanFields c gs)
    (unique : (fs.map (·.name)).Nodup) :
    ExplicitChildren d depth k c a m fs gs (PendingField Φ Γ c depth k) := by
  intro f g x e τ site _ pending
  obtain ⟨v,s,eq,plain⟩ := values _ _ (List.mem_of_find?_eq_some site.found)
  exact False.elim (pending v s (Option.some.inj eq) plain
    (congrArg Check.Field.ty (site.sameDeclaration unique)))

def FieldValues (d depth k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (a m : St)
    (fs : List Check.Field) (gs : Entries) : Prop :=
  ExplicitChildren d depth k c a m fs gs (PendingField Φ Γ c depth k)

/-- Only the context actually selected by the translated base needs
field proofs. The scan and checker start for the base are fixed. -/
def ExplicitRow (d depth k id : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (a m mid : St) (fs : List Check.Field) (gs : Entries) : Option SExpr → Prop
  | none => FieldValues d depth k Φ Γ c a m fs gs
  | some e => ∀ {v}, (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid) →
    AtTypeScan depth (scanCx c) (k+1) e →
    ∃ term, trAt (k+1) Φ Γ c τ e = .ok term ∧
      ((∃ name, term.e = .var name) → FieldValues d depth k Φ Γ c a m fs gs) ∧
      ((∀ name, term.e ≠ .var name) →
        FieldValues d depth k Φ (Γ.extend (c.temp "base") τ) c.deeper a m fs gs)

theorem RecordScan.explicitRow {ts : List Ty} (scan : RecordScan depth k c fs gs base)
    (rows : RowChecks d fs a gs m) (finish : RowFinish d id fs gs m base mid)
    (explicit : AllExplicit gs)
    (children : ExplicitRow d depth k id Φ Γ c (Front.tupTy ts) a m mid fs gs base) :
    BodyExpr.RowChildren Φ Γ c k fs ts gs base := by
  cases base with
  | none => exact scan.explicitFields rows finish explicit (closeExplicit children)
  | some e =>
    cases finish with
    | update check =>
      obtain ⟨term,run,simple,computed⟩ := children check (scan.2 _ rfl)
      have deeper : RecordScan depth k c.deeper fs gs (some e) := scan
      exact ⟨term,run,
        fun var => scan.explicitFields rows (.update check) explicit (closeExplicit (simple var)),
        fun bound => deeper.explicitFields rows (.update check) explicit
          (closeExplicit (computed bound))⟩

/-- No declaration-order lookup, layout, local scan or inherited
projection is supplied by the caller. -/
theorem scannedExplicit
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs)
    (rows : RowChecks d fs a gs m) (finish : RowFinish d id fs gs m base mid)
    (explicit : AllExplicit gs)
    (children : a.body = b.body → a.within = b.within →
      ExplicitRow d (depth-1) (n-2) id Φ Γ c τ a m mid fs gs base) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ := by
  obtain ⟨_,ts,rfl,layout,_⟩ := here.structLayout selected plain ty decl rows finish
  obtain ⟨k,rfl,pass⟩ := structBudget layout scan
  apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
  exact BodyExpr.rowTerm layout (pass.explicitRow rows finish explicit
    (children start.scope.1 start.scope.2)) p args

/-- The direct first-field path supports Self and a resolved ordinary
owner. Both the checker run and the path use the same declaration. -/
def FirstEntry (b : St) (p : _root_.Surface.Path) (args : List _root_.Surface.TypeExpr)
    (gs : Entries) (f : Check.Field) (e : SExpr) : Prop :=
  args = [] ∧ ∃ x rest id name fields, gs = (x,some e)::rest ∧
    b.types[id]? = some ⟨name,.struct fields⟩ ∧
    ((∃ y, p.segments = [y] ∧ y.text = "Self" ∧ b.body.owner = some (.def_ id)) ∨
     (∃ u y, (Check.scopedPath p).run b = .ok ((u,[y]),b) ∧
       y.text ≠ "Self" ∧ b.genericStructs.contains (b.units[u]!.pre ++ y.text) = false ∧
       b.names.get? (b.units[u]!.pre ++ y.text) = some (.def_ id))) ∧
    fields.find? (·.name == x.text) = some f

/-- Recover the visit with the declaration's expected layout. The
selected path and the local scan can differ in fuel at an annotated
let. Subtract four from each, independently. -/
theorem Visit.firstEntry {σ : Ty}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (entry : FirstEntry b p args gs f e)
    (layout : c.lay f.ty = .ok σ) (room : k+4 ≤ fuel)
    (scan : Scanned depth (scanCx c) k (.value e)) :
    ∃ i r u v z, d = i+2 ∧ Visit rs i b e (some f.ty) r u v z (fuel-4) Γ c σ := by
  obtain ⟨rfl,x,rest,id,name,fields,rfl,record,resolved,lookup⟩ := entry
  obtain ⟨v,z,_,expr,_⟩ := firstFieldRun record resolved lookup here.body
  have path : ValuePath rs Γ c d b e (some f.ty) (fuel-4) := by
    refine .firstField (fs := rest) (s := s) (w := w) ?_ plain record resolved lookup
    rw [Nat.sub_add_cancel (by omega : 4 ≤ fuel)]
    exact here.path
  obtain ⟨i,r,u,rfl,trace⟩ := BodyExpr.traceExpr expr
  obtain ⟨q,inner,expected,_⟩ := trace.continuation
  have opened : ∃ sc : ScanCx, sc.toCx = scanCx c ∧
      visit depth sc k (.value e) = .ok () := ⟨_,rfl,scan⟩
  obtain ⟨sc,same,passed⟩ := opened
  refine ⟨i,r,u,v,z,rfl,here.checked,here.clear,path,here.frame,here.finalState,
    scannedValueSite same passed,trace.body,⟨q,inner,expected⟩,expr,?_⟩
  rw [trace.expectedLayout,← here.finalState]
  rw [Cx.lay] at layout
  split at layout <;> cases layout
  assumption

/-- Each field spends the same four units, independently of the
number of earlier writes. Only its checker input depends on the prefix. -/
theorem ExplicitSite.visit {σ : Ty} {j : Nat}
    (site : ExplicitSite d depth k c a m fs gs f g x e)
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid)
    (layout : c.lay g.ty = .ok σ) (room : j+4 ≤ fuel)
    (scan : Scanned depth (scanCx c) j (.value e)) :
    ∃ i u r q v z, d = i+2 ∧ WrittenField d b p args gs base s w u x e g ∧
      Visit rs i u e (some g.ty) r q v z (fuel-4) Γ c σ := by
  obtain ⟨u,v,z,field,frame,expr⟩ := site.indexed here ty route
  have path : ValuePath rs Γ c d u e (some g.ty) (fuel-4) := by
    refine .written ?_ plain field
    rw [Nat.sub_add_cancel (by omega : 4 ≤ fuel)]
    exact here.path
  obtain ⟨i,r,q,rfl,trace⟩ := BodyExpr.traceExpr expr
  obtain ⟨z',inner,expected,_⟩ := trace.continuation
  obtain ⟨sc,same,pass,_⟩ := contextOf (scanCx c)
  refine ⟨i,u,r,q,v,z,rfl,field,here.checked,here.clear,path,frame,here.finalState,
    scannedValueSite same ((pass _ _ _).mpr scan),trace.body,⟨z',inner,expected⟩,expr,?_⟩
  rw [trace.expectedLayout,← here.finalState]
  rw [Cx.lay] at layout
  split at layout <;> cases layout
  assumption

/-- Each shorthand is interpreted at its own identifier and at the
layout of the declaration chosen by the checker. -/
def RowShorts (b : St) (c : Cx) (fs : List Check.Field) (gs : Entries) : Prop :=
  ∀ {f : Check.Field} {x σ}, f ∈ fs → fs.find? (·.name == f.name) = some f →
    gs.find? (·.1.text == f.name) = some (x,none) → c.lay f.ty = .ok σ → Short b c x f σ

theorem RowChecks.localShorts (rows : RowChecks d fs a gs m) (scopeEq : a.body = b.body)
    (locals : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → LocalShort b f) :
    RowShorts b c fs gs :=
  fun mem first found lay =>
    rows.localShort scopeEq (fieldScopes d gs) first found lay (locals mem found)

theorem RowShorts.deeper (shorts : RowShorts b c fs gs) : RowShorts b c.deeper fs gs := by
  intro f x σ mem first found lay
  cases shorts mem first found lay with
  | localName seen ordinary accepted layout simple plain =>
    exact .localName seen ordinary accepted layout simple plain
  | constructorName free res types index => exact .constructorName free res types index

/-- Merge explicit destinations and shorthand fields in declaration
order. Only missing entries need an inherited projection. -/
theorem RecordScan.checkedRow {ts : List Ty}
    {term : Option (Tm Φ Γ (Front.tupTy ts))}
    (scan : RecordScan depth k c fs gs base)
    (mappedFields : fs.mapM (c.lay ·.ty) = .ok ts) (slots : BodyStmt.Guard.Layouts c (fs.map (·.ty)) ts)
    (scope : BodyEntry.Scope b Γ c)
    (rows : RowChecks d fs a gs m) (finish : RowFinish d id fs gs m base mid)
    (spread : term.isSome = base.isSome)
    (children : FieldValues d depth k Φ Γ c a m fs gs)
    (names : (fs.map (·.name)).Nodup)
    (shorts : RowShorts b c fs gs) :
    ∃ xs, Families.Records.Row k c gs term 0 fs ts xs := by
  have types : ∀ (i : Nat) (f : Check.Field), fs[i]? = some f → ∃ σ, c.lay f.ty = .ok σ ∧ ts[i]? = some σ := by
    intro i f field
    obtain ⟨σ,hit,lay⟩ := slots i f.ty (by simp [field])
    exact ⟨σ,by rw [Cx.lay,lay]; rfl,hit⟩
  obtain ⟨us,mapped,length,_⟩ := BodyLayout.batch
    (f := fun f : Check.Field => c.lay f.ty) (P := fun i σ => ts[i]? = some σ) types
  rw [mappedFields] at mapped
  cases mapped
  refine suppliedRow scope length.symm ?_
  intro i f σ field ty
  obtain ⟨_,lay,same⟩ := types i f field
  cases Option.some.inj (same.symm.trans ty)
  have mem := List.mem_of_getElem? field
  unfold Supplied
  cases found : gs.find? (·.1.text == f.name) with
  | none =>
    obtain ⟨_,_,eq,_⟩ := scan.inherited finish mem found
    rw [spread,eq]; rfl
  | some entry =>
    obtain ⟨x,_ | e⟩ := entry
    · exact ⟨shorts mem (firstDeclaration names mem) found lay,
        scan.shortRoom (List.mem_of_find?_eq_some found)⟩
    obtain ⟨pre,rest,u,v,g,sc,pos,first,decl,check,last,same,child,dest⟩ :=
      scan.written (f := f) rows found
    cases check with
    | explicit run =>
      exact closeExplicit children (f := f) (g := g) (x := x) (e := e)
        ⟨mem,found,decl,⟨pre,rest,u,v,_,pos,first,run,last⟩,sc,same,child,dest⟩ lay

/-- A computed spread is evaluated once. Inherited fields project
from that binding, and the same extended environment serves both the
checked shorthand reads and the explicit destinations. -/
theorem RecordScan.computedUpdate {ts : List Ty} {name : String}
    {term : Tm Φ Γ (Front.tupTy ts)}
    (scan : RecordScan depth k c fs gs (some e))
    (layout : Families.Records.Layout c s id name fs ts) (slots : BodyStmt.Guard.Layouts c (fs.map (·.ty)) ts)
    (scope : BodyEntry.Scope b (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper)
    (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m (some e) mid)
    (names : (fs.map (·.name)).Nodup)
    (shorts : RowShorts b c fs gs)
    (child : trAt (k+1) Φ Γ c (Front.tupTy ts) e = .ok term)
    (nonvar : ∀ v, term.e ≠ .var v)
    (children : FieldValues d depth k Φ (Γ.extend (c.temp "base") (Front.tupTy ts))
      c.deeper a m fs gs) :
    BodyExpr.Ready (k+2) Φ Γ c (.mk (.struct p args gs (some e)) s) (Front.tupTy ts) := by
  have deeper : RecordScan depth k c.deeper fs gs (some e) := scan
  have lay : Families.Records.Layout c.deeper s id name fs ts :=
    ⟨layout.plain,layout.ty,layout.lay,layout.decl,layout.types⟩
  obtain ⟨bound,read⟩ := freshRead (Φ := Φ) (Γ := Γ) (τ := Front.tupTy ts) (c.temp "base")
  obtain ⟨_,written⟩ := deeper.checkedRow (term := some bound)
    lay.types slots scope rows finish rfl children names shorts.deeper
  exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    ⟨_,Families.Records.computed layout child nonvar read written p args⟩

/-- Reopen the spread after all override checks. The enclosing
nominal type supplies its layout, and the trace supplies its input,
output and the smaller checker depth. -/
theorem Visit.spread {v : V}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some e)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (room : k+2 ≤ fuel)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (run : (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid))
    (passed : AtTypeScan depth (scanCx c) (k+1) e) :
    ∃ i r q, d = i+2 ∧ Visit rs i m e (some (.def_ id)) r q v mid (fuel-2) Γ c τ ∧
      Scanned depth (scanCx c) k (.value e) := by
  have last : CheckedSpread d b p args gs s w m e id :=
    .atEnd here.body ty start decl rows run
  have scan := here.spreadScan selected last passed
  have path : ValuePath rs Γ c d m e (some (.def_ id)) (fuel-2) := by
    refine .spread ?_ plain last
    rw [Nat.sub_add_cancel (by omega : 2 ≤ fuel)]
    exact here.path
  obtain ⟨body,within⟩ := rows.scope (fieldScopes d gs)
  have stable := body.trans start.scope.1
  have effect := start.progress.trans rows.progress
  have lexical : BodyStmt.Guard.Lexical b m :=
    ⟨within.trans start.scope.2,effect.cur,effect.record,by rw [stable],by rw [stable],by rw [stable]⟩
  obtain ⟨i,r,q,rfl,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  obtain ⟨sc,same,job,_⟩ := contextOf (scanCx c)
  refine ⟨i,r,q,rfl,⟨here.checked,here.clear,path,lexical.frame here.frame,here.finalState,
    scannedValueSite same ((job _ _ _).mpr scan),trace.body,⟨_,inner,meet⟩,run,?_⟩,scan⟩
  rw [trace.expectedLayout,← ty]
  exact here.rawLayout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
