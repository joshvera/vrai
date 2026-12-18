import Pipeline.Surface.Tr.Whole.Records.BodyRecordCtor
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication
import Pipeline.Surface.Tr.Whole.Records.BodyRecordConversion
import Pipeline.Surface.Tr.Whole.Records.BodyRecordExplicit
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordGuardLocals
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNullary
import Pipeline.Surface.Tr.Whole.Records.BodyRecordBranchScan

/-! F0019, #440. The induction decreases the checker's body depth.
The path identifies an occurrence. The local scan supplies the fuel
actually available to the translator at that occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyStmt (scanCx)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {e : SExpr} {s : Span}

/-- These cases have no direct rule below. Recorded conversions have
their own obligation, and guarded matches fail the scan outright. -/
def OtherValue (b : St) (c : Cx) : ExprKind → Prop
  | .path p => ¬ LocalPath b p ∧ PendingPath c p
  | .genericPath .. | .struct .. => False
  | .bool .. | .selfValue | .field .. | .component .. | .tuple .. | .match_ .. | .guardedMatch .. => False
  | _ => True

def SmallerValues (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (d : Nat) : Prop :=
  ∀ {i b x w r m v z f τ depth n}, i ≤ d →
    Visit rs i b x w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value x) → BodyExpr.Ready n Φ Γ c x τ

open Families.Records (Entries)
open BodyLimits.Failure (immediate)

variable {p : _root_.Surface.Path} {args : List TypeExpr} {gs : Entries}
  {a m : St} {fs : List Check.Field} {base : Option SExpr} {id : Nat}

/-- The smaller value induction already covers a direct first entry.
Keep the cases that bypass the value scan or need a nested conversion. -/
def ViaFirst (b : St) (c : Cx) (p : _root_.Surface.Path) (args : List TypeExpr)
    (gs : Entries) (f : Check.Field) (e : SExpr) : Prop :=
  FirstEntry b p args gs f e ∧
    (immediate c e || (natNested f.ty && (c.wantAtRec c.unit e.sp).isNone)) = false

def RemainingRow (d depth k id : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (b a m mid : St) (p : _root_.Surface.Path) (args : List TypeExpr)
    (fs : List Check.Field) (gs : Entries) : Option SExpr → Prop
  | none => ExplicitChildren d depth k c a m fs gs fun f g σ e =>
      ¬ViaFirst b c p args gs f e → PendingField Φ Γ c depth k f g σ e
  | some e => ExplicitRow d depth k id Φ Γ c τ a m mid fs gs (some e)

theorem closeFirstEntry
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (other : RemainingRow d depth (n-2) id Φ Γ c τ b a m mid p args fs gs base) :
    ExplicitRow d depth (n-2) id Φ Γ c τ a m mid fs gs base := by
  cases base with
  | some => exact other
  | none =>
    intro f g x e σ site layout
    by_cases first : ViaFirst b c p args gs f e
    case neg => exact other site layout first
    intro _ _
    rw [first.2]
    simp only [Bool.false_eq_true,↓reduceIte]
    intro j cost scan
    obtain ⟨i,r,u,v,z,eq,sub⟩ := here.firstEntry plain first.1 layout (by omega) scan
    exact smaller (by omega) sub (by omega) scan

/-- Ordinary destinations only need the checker's selected declaration
to have the requested layout. Neither the source index nor the form
of the owner or earlier fields restricts this case. -/
def OtherFields (d depth k : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (a m : St) (fs : List Check.Field) (gs : Entries) : Prop :=
  ExplicitChildren d depth k c a m fs gs fun f g σ e =>
    ¬(c.lay g.ty = .ok σ ∧
      (immediate c e || (natNested f.ty && (c.wantAtRec c.unit e.sp).isNone)) = false) →
      PendingField Φ Γ c depth k f g σ e

private theorem closeOrdinary {k : Nat}
    (other : OtherFields d depth k Φ Γ c a m fs gs)
    (child : ∀ {f g x e σ j}, ExplicitSite d depth k c a m fs gs f g x e →
      c.lay g.ty = .ok σ → k = j+2 → Scanned depth (scanCx c) j (.value e) →
      BodyExpr.Ready j Φ Γ c e σ) :
    FieldValues d depth k Φ Γ c a m fs gs := by
  intro f g x e σ site layout
  by_cases direct : c.lay g.ty = .ok σ ∧
      (immediate c e || (natNested f.ty && (c.wantAtRec c.unit e.sp).isNone)) = false
  case neg => exact other site layout direct
  intro _ _
  rw [direct.2]
  simp only [Bool.false_eq_true,↓reduceIte]
  intro j
  exact child site direct.1

theorem closeWritten
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid)
    (other : OtherFields d depth (n-2) Φ Γ c a m fs gs) :
    FieldValues d depth (n-2) Φ Γ c a m fs gs := by
  apply closeOrdinary other
  intro f g x e σ j site layout cost scan
  obtain ⟨i,u,r,q,v,z,eq,_,sub⟩ :=
    site.visit here plain ty route layout (by omega) scan
  exact smaller (by omega) sub (by omega) scan

section
open BodyLayout.PathVisit (owner resOwner innerOwner expectedOwner exprOwner inactiveOwner)
open BodyHistory.Pass (Progress step)

private theorem rowOwner (rows : RowChecks d fs a gs m) : owner m = owner a := by
  induction rows with
  | nil => rfl
  | cons _ checked _ ih =>
    cases checked with
    | explicit expr => exact ih.trans (exprOwner expr)
    | shorthand path _ =>
      exact ih.trans (inactiveOwner fun {focus} _ h =>
        (((BodyHistory.Slots.step d).pathExprAt (k := focus) _ _ trivial) h path).1)

private theorem FieldRoute.afterRows (route : FieldRoute d b p args gs w id base fs a m mid) :
    Progress true m mid ∧ owner mid = owner m := by
  cases route with
  | record _ _ finish =>
    cases finish with
    | whole => exact ⟨.refl _,rfl⟩
    | update run => exact ⟨((step d).exprAt _ _).progress run,exprOwner run⟩
  | named _ _ _ _ note =>
    exact ⟨(BodyHistory.Pass.Safe.noteRes _ _).progress note,resOwner note⟩

/-- Follow the write made during a shorthand path across the remaining
entries and the spread or constructor tag, then the recording wrappers. -/
theorem Visit.shortWrite {pre rest x u v start stop r k}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (position : gs = pre ++ (x,none)::rest)
    (earlier : RowChecks d fs a pre u) (later : RowChecks d fs v rest m)
    (before : Progress true u start)
    (note : (Check.noteRes x.span r).run start = .ok ((),stop))
    (post : Progress true stop v) (mode : owner v = owner start) :
    c.resAtRec c.unit x.span = some r := by
  have mem : (x,none) ∈ gs := by rw [position]; simp
  obtain ⟨tail,same⟩ := route.afterRows
  obtain ⟨_,inner,meet⟩ := here.recorded
  exact here.writtenAt selected trivial
    (route.before.1.trans (earlier.progress.trans before)) note
    ((post.trans (later.progress.trans tail)).during.trans (here.during selected))
    ((expectedOwner meet).trans ((innerOwner here.body inner).trans
      (same.trans ((rowOwner later).trans mode)))) (scan.shortResolution mem).1

/-- A visible shorthand writes the actual local spelling. This also
covers receiver names and fields requiring a Nat conversion. -/
theorem Visit.shortLocal {x : Ident} {t info k}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m) (mem : (x,none) ∈ gs)
    (seen : (b.body.scopes.findSome? fun sc => sc.lookup x.text) = some (t,info)) :
    c.resAtRec c.unit x.span = some (.local_ x.text) := by
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨u,f,v,earlier,_,checked,later⟩ := rows.atField
  have body := (earlier.scope (fieldScopes d pre)).1.trans route.before.2.1
  rw [← body] at seen
  cases checked with
  | shorthand path _ =>
    obtain ⟨_,note⟩ := localPathRun (x := x) rfl seen path
    exact here.shortWrite selected scan route rfl earlier later (.refl _) note (.refl _) (resOwner note)

/-- With no checker local, the two other nonconstructor writes are
excluded by the scan. The surviving tag selects a nullary payload
in the final layout, including after a computed spread. -/
theorem Visit.shortConstructor {x : Ident} {f : Check.Field} {k σ}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m) (mem : (x,none) ∈ gs)
    (first : fs.find? (·.name == x.text) = some f)
    (layout : c.lay f.ty = .ok σ)
    (absent : (b.body.scopes.findSome? fun sc => sc.lookup x.text) = none) :
    ∃ t i pts, c.resAtRec c.unit x.span = some (.ctor t i) ∧ 0 < k ∧
      σ = Front.sumTy pts ∧ c.payloadTys t = .ok pts ∧ pts[i]? = some .bool := by
  have allowed := (scan.shortResolution mem).2
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨u,g,v,earlier,decl,checked,later⟩ := rows.atField
  rw [first] at decl
  cases decl
  have body := (earlier.scope (fieldScopes d pre)).1.trans route.before.2.1
  rw [← body] at absent
  have registered := registryLater (here.registry selected)
    ((route.before.1.tables rfl).trans earlier.tables)
  cases checked with
  | @shorthand val _ path accepted =>
    cases d with
    | zero => rw [Check.pathExprAt] at path; contradiction
    | succ d =>
      rcases pathAlternatives registered path with localHit | other | ctor
      · obtain ⟨y,_,_,seg,seen⟩ := localHit
        cases List.cons.inj seg |>.1
        rw [absent] at seen
        contradiction
      · rcases other with ⟨key,z,pos,note,run⟩ | ⟨j,i,_,note⟩
        · have hit := here.shortWrite selected scan route rfl earlier later (.refl _) note
            (((step d).constTyAt _ _).progress run)
            ((BodyLayout.PathVisit.constOwner run).trans (resOwner note))
          simp [hit] at allowed
        have hit := here.shortWrite selected scan route rfl earlier later (.refl _) note
          (.refl _) (resOwner note)
        simp [hit] at allowed
      obtain ⟨z,cs,i,name,before,row,index,note⟩ := ctor
      have hit := here.shortWrite selected scan route rfl earlier later before note
        (.refl _) (resOwner note)
      have clear : c.st.opaqueTys = [] := by
        obtain ⟨_,_,hc⟩ := here.checked
        obtain ⟨history⟩ := BodyHistory.checkedHistory hc
        rw [here.finalState]
        exact BodyHistory.Pass.noOpaque history
      have lay : Front.lay c.st Front.layDepth val.ty = some σ := by
        rw [BodyExpr.compatibleLayout accepted]
        rw [Cx.lay] at layout
        split at layout <;> cases layout
        assumption
      have posted := (BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note
      have tail := posted.trans (later.progress.trans route.afterRows.1)
      obtain ⟨pts,types⟩ := nullarySlot clear ((tail.tables rfl).trans (here.tables selected))
        row index lay
      exact ⟨_,_,pts,hit,scan.shortRoom mem _ _ hit,types⟩

end

/-- The two shorthand branches supported by the row translator.
A free name must be absent on both sides of the translation. -/
def DirectShort (b : St) (c : Cx) (f : Check.Field) : Prop :=
  LocalShort b f ∨
    ((b.body.scopes.findSome? fun sc => sc.lookup f.name) = none ∧ c.locals.lookup f.name = none)

/-- The only remaining possible target-only binding has the spelling
of the internal action alias. Ordinary free shorthands need no second
lookup assumption, even beneath matching guards. -/
theorem Visit.freeShort {f : Check.Field}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (absent : BodyBindings.visible b f.name = none) (ordinary : f.name ≠ "(step)") :
    DirectShort b c f := by
  obtain ⟨_,_,hc⟩ := here.checked
  refine .inr ⟨absent,Classical.byContradiction fun hit => ?_⟩
  exact ordinary ((here.path.localConflict selected absent hit).step hc selected here.clear).1

theorem Visit.rowShorts {k}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (direct : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f) :
    RowShorts b c fs gs := by
  intro f x σ mem first found lay
  rcases direct mem found with localHit | ⟨absent,free⟩
  · exact rows.localShort route.before.2.1 (fieldScopes d gs) first found lay localHit
  have key := List.find?_some found
  have name : x.text = f.name := eq_of_beq key
  obtain ⟨_,_,_,hit,_,rfl,types,index⟩ := here.shortConstructor selected scan route rows
    (List.mem_of_find?_eq_some found) (f := f) (by rw [name]; exact first) lay
    (by rw [name]; exact absent)
  exact .constructorName free hit types index

/-- Local and constructor shorthands share the smaller value induction
with fully explicit rows. The shorthand itself is a path check. -/
theorem scannedLocalRow
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs mid)
    (full : CompleteRow fs gs) (names : (fs.map (·.name)).Nodup)
    (shorts : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f)
    (other : OtherFields d (depth-1) (n-2) Φ Γ c a mid fs gs) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs none) s) τ := by
  obtain ⟨_,ts,rfl,layout,slots⟩ := here.structLayout selected plain ty decl rows (.whole full)
  obtain ⟨k,rfl,pass⟩ := structBudget layout scan
  obtain ⟨_,written⟩ := pass.checkedRow (id := id) (term := (none : Option (Tm Φ Γ (Front.tupTy ts))))
    layout.types slots here.frame.scope rows (.whole full) rfl
    (closeWritten here plain fits smaller ty (.record start decl (.whole full)) other) names
    (here.rowShorts selected pass (.record start decl (.whole full)) rows shorts)
  exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    ⟨_,Families.Records.construct layout written p args⟩

/-- A variable spread leaves the environment unchanged, including
at shorthand overrides. Its checked base follows all the overrides. -/
theorem scannedLocalUpdate {spread : SExpr}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs (some spread)) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m (some spread) mid)
    (names : (fs.map (·.name)).Nodup)
    (shorts : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f)
    (child : ∀ {v}, (Check.exprAt d spread (some (.def_ id))).run m = .ok (v,mid) →
      BodyLimits.AtTypeScan (depth-1) (scanCx c) (n-2+1) spread →
      ∃ term name, trAt (n-2+1) Φ Γ c τ spread = .ok term ∧ term.e = .var name)
    (other : OtherFields d (depth-1) (n-2) Φ Γ c a m fs gs) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs (some spread)) s) τ := by
  obtain ⟨_,ts,rfl,layout,slots⟩ := here.structLayout selected plain ty decl rows finish
  obtain ⟨k,rfl,pass⟩ := structBudget layout scan
  cases finish with
  | update check =>
    obtain ⟨term,_,run,isVar⟩ := child check (pass.2 _ rfl)
    obtain ⟨_,written⟩ := pass.checkedRow (id := id) (term := some term)
      layout.types slots here.frame.scope rows (.update check) rfl
      (closeWritten here plain fits smaller ty (.record start decl (.update check)) other) names
      (here.rowShorts selected pass (.record start decl (.update check)) rows shorts)
    exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
      ⟨_,Families.Records.update layout run isVar written p args⟩

/-- Both spread forms require only the exceptional destinations.
The translated term selects the environment for those obligations. -/
def IndexedRow (d depth k id : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (a m mid : St) (fs : List Check.Field) (gs : Entries) : Option SExpr → Prop
  | none => OtherFields d depth k Φ Γ c a m fs gs
  | some e => ∀ {v}, (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid) →
    BodyLimits.AtTypeScan depth (scanCx c) (k+1) e →
    ∀ {term}, trAt (k+1) Φ Γ c τ e = .ok term →
      ((∃ name, term.e = .var name) → OtherFields d depth k Φ Γ c a m fs gs) ∧
      ((∀ name, term.e ≠ .var name) →
        OtherFields d depth k Φ (Γ.extend (c.temp "base") τ) c.deeper a m fs gs)

/-- With unique declarations all written destinations close from
the checked visit and the smaller values. A computed spread changes
locals, but the field's recorded type and conversion scan are shared. -/
theorem Visit.otherFields {k : Nat} {Δ : TyEnv} {cx : Cx}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid)
    (names : (fs.map (·.name)).Nodup) (same : scanCx cx = scanCx c)
    (child : ∀ {f g x e σ j}, ExplicitSite d depth k cx a m fs gs f g x e →
      cx.lay g.ty = .ok σ → k = j+2 → Scanned depth (scanCx cx) j (.value e) →
      BodyExpr.Ready j Φ Δ cx e σ) :
    OtherFields d depth k Φ Δ cx a m fs gs := by
  intro f g x rhs σ site layout miss _ pending
  have eq := site.sameDeclaration names
  subst g
  have original : ExplicitSite d depth k c a m fs gs f f x rhs := by
    refine ⟨site.member,site.found,site.decl,site.checked,?_⟩
    rw [← same]
    exact site.passed
  have readCx : cx.tyAtRec cx.unit rhs.sp = c.tyAtRec c.unit rhs.sp :=
    congrArg (fun z => z.tyAtRec z.unit rhs.sp) same
  have wantCx : cx.wantAtRec cx.unit rhs.sp = c.wantAtRec c.unit rhs.sp :=
    congrArg (fun z => z.wantAtRec z.unit rhs.sp) same
  have immCx : immediate cx rhs = immediate c rhs := by
    change immediate (scanCx cx) rhs = immediate (scanCx c) rhs
    rw [same]
  cases imm : immediate cx rhs with
  | true =>
    obtain ⟨_,_,bits,read⟩ := original.immediateType here selected ty route
      (immCx.symm.trans imm)
    exact False.elim (pending (DirectBits.ofImmediate site bits layout (readCx.trans read) imm))
  | false =>
    have active : (immediate cx rhs ||
        (natNested f.ty && (cx.wantAtRec cx.unit rhs.sp).isNone)) = true := by
      have yes (b : Bool) (h : b ≠ false) : b = true := by cases b <;> trivial
      exact yes _ (fun bad => miss ⟨layout,bad⟩)
    rw [imm] at active
    rw [active,ite_eq_left rfl]
    simp only [Bool.false_or,Bool.and_eq_true,Option.isNone_iff_eq_none] at active
    obtain ⟨src,j,read,scan,cost,value⟩ := original.nestedScan here selected ty route active.1 (wantCx.symm.trans active.2)
    have lay : Front.lay cx.st Front.layDepth f.ty = some σ := by
      rw [Cx.lay] at layout
      split at layout <;> cases layout
      assumption
    have ready := child site layout cost (by rw [same]; exact value)
    rw [cost]
    exact nestedDestination active.1 active.2 (readCx.trans read) ready (PartsAt.ofScan scan lay)

/-- The same checked row serves constructors, variable spreads and
computed spreads. Literal destinations use their protected recording
even when no smaller value visit is available. -/
theorem Visit.flatRow {k : Nat}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (finish : RowFinish d id fs gs m base mid)
    (names : (fs.map (·.name)).Nodup) (flat : ∀ f ∈ fs, natNested f.ty = false) :
    IndexedRow d depth k id Φ Γ c τ a m mid fs gs base := by
  have close : ∀ {f g x e σ}, ExplicitSite d depth k c a m fs gs f g x e →
      c.lay f.ty = .ok σ → ¬ DirectBits f σ e →
      c.lay g.ty = .ok σ ∧
        (immediate c e || (natNested f.ty && (c.wantAtRec c.unit e.sp).isNone)) = false := by
    intro f g x e σ site layout pending
    have same := site.sameDeclaration names
    rw [← same,flat _ site.member]
    refine ⟨layout,?_⟩
    cases imm : immediate c e with
    | false => rfl
    | true =>
      obtain ⟨_,_,bits,read⟩ := site.immediateType here selected ty (.record start decl finish) imm
      rw [← same] at bits read
      exact False.elim (pending (DirectBits.ofImmediate site bits layout read imm))
  cases base with
  | none =>
    intro f g x e σ site layout miss _ pending
    exact False.elim (miss (close site layout pending))
  | some spread =>
    intro _ _ _ _ _
    constructor
    · intro _ f g x e σ site layout miss _ pending
      exact False.elim (miss (close site layout pending))
    · intro _ f g x e σ site layout miss _ pending
      exact False.elim (miss (close
        ⟨site.member,site.found,site.decl,site.checked,site.passed⟩ layout pending))

/-- Only the overrides depend on the form of the translated base.
The same smaller visit supplies that term for explicit and mixed rows. -/
theorem spreadTerm {v : V} {k : Nat}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some e)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (room : k+2 ≤ fuel)
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (run : (Check.exprAt d e (some (.def_ id))).run m = .ok (v,mid))
    (passed : BodyLimits.AtTypeScan depth (scanCx c) (k+1) e) :
    ∃ term, trAt (k+1) Φ Γ c τ e = .ok term := by
  obtain ⟨i,r,q,level,sub,scan⟩ := here.spread selected plain room ty start decl rows run passed
  exact (smaller (by omega) sub (by omega) scan).2

/-- The generated base slot cannot capture a local or a checker
alias. Computed updates increase the depth but retain the live names. -/
theorem ValuePath.baseSpace (path : ValuePath rs Γ c d b e w n) :
    c.temp "base" ∉ c.live := by
  suffices ∀ a : Cx, a.temp "base" ∉ c.live from this c
  induction path with
  | predicate site | returned site _ _ | rhs site _ | guard site =>
    exact site.path.recordBaseFresh
  | computed _ _ _ _ ih => exact ih
  | _ => assumption

theorem Visit.baseFrame
    (here : Visit rs d b e w raw mid result after fuel Γ c τ) (σ : Ty) :
    BodyStmt.Frame b (Γ.extend (c.temp "base") σ) c.deeper := by
  have frame : BodyStmt.Frame b (Γ.extend (c.temp "base") σ) c := by
    apply here.frame.preserve
    intro y live
    have ne : y ≠ c.temp "base" := fun eq => here.path.baseSpace (eq ▸ live)
    simp [TyEnv.extend,ne]
  exact ⟨frame.unit,frame.owner,frame.active,frame.recording,
    ⟨frame.scope.receiver,frame.scope.visible⟩⟩

/-- Reuse the exact input state and expression trace of the written
field. Only the target path and frame acquire the computed base. -/
theorem ExplicitSite.computedVisit {f g x spread} {σ : Ty} {j k : Nat}
    (site : ExplicitSite d depth k c.deeper a m fs gs f g x e)
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (finish : RowFinish d id fs gs m (some spread) mid)
    (held : ComputedBase Γ c d b p args gs s w spread τ fuel)
    (layout : c.lay g.ty = .ok σ) (room : j+4 ≤ fuel)
    (scan : Scanned depth (scanCx c) j (.value e)) :
    ∃ i u r q v z, d = i+2 ∧ Visit rs i u e (some g.ty) r q v z (fuel-4)
      (Γ.extend (c.temp "base") τ) c.deeper σ := by
  have original : ExplicitSite d depth k c a m fs gs f g x e :=
    ⟨site.member,site.found,site.decl,site.checked,site.passed⟩
  obtain ⟨i,u,r,q,v,z,rfl,field,sub⟩ :=
    original.visit here plain ty (.record start decl finish) layout room scan
  have path : ValuePath rs (Γ.extend (c.temp "base") τ) c.deeper (i+2) u e (some g.ty) (fuel-4) := by
    have cost := Nat.sub_add_cancel (by omega : 4 ≤ fuel)
    exact .computed (by rw [cost]; exact here.path) plain field (by rw [cost]; exact held)
  obtain ⟨sc,same,job,_⟩ := contextOf (scanCx c.deeper)
  exact ⟨i,u,r,q,v,z,rfl,sub.checked,sub.clear,path,sub.baseFrame τ,sub.finalState,
    scannedValueSite same ((job _ _ _).mpr scan),sub.body,sub.recorded,sub.effective,sub.layout⟩

/-- The checked history supplies every final struct row, including
Self and both inferred and explicit specializations. -/
theorem Visit.publications
    (here : Visit rs d b e w raw mid result after fuel Γ c τ) :
    PublishedRows c.st.types := by
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  rw [here.finalState]
  exact checkedPublications history

/-- With unique field names the same smaller induction covers written
entries for both struct and constructor rows in the caller's scope. -/
theorem Visit.indexedOther {k : Nat}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : k+2 ≤ fuel)
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (route : FieldRoute d b p args gs w id base fs a m mid)
    (names : (fs.map (·.name)).Nodup) :
    OtherFields d depth k Φ Γ c a m fs gs := by
  intro f g x e σ site lay
  refine here.otherFields selected ty route names rfl ?_ site lay
  intro f' g' x' e' σ' j hit slot cost value
  obtain ⟨i,u,r,q,v,z,level,_,sub⟩ := hit.visit here plain ty route slot (by omega) value
  exact smaller (by omega) sub (by omega) value

/-- Once the checker and the translator agree on field declarations,
the smaller induction supplies every written field, independent of
the result of translating the base. -/
theorem Visit.indexedFields
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m base mid) :
    IndexedRow d (depth-1) (n-2) id Φ Γ c τ a m mid fs gs base := by
  obtain ⟨_,_,eq,layout,_⟩ := here.structLayout selected plain ty decl rows finish
  obtain ⟨k,rfl,_⟩ := structBudget layout scan
  have names := (here.publications.record layout.decl).names
  have ordinary : OtherFields d (depth-1) k Φ Γ c a m fs gs :=
    here.indexedOther (depth := depth-1) selected plain fits smaller ty
      (.record start decl finish) names
  cases base with
  | none => exact @ordinary
  | some spread =>
    intro v check _ term run
    refine ⟨fun _ => @ordinary,?_⟩
    intro nonvar f g x e σ site lay
    refine here.otherFields (cx := c.deeper) selected ty (.record start decl finish) names rfl ?_ site lay
    have held : ComputedBase Γ c d b p args gs s w spread τ fuel :=
      .checked (.atEnd here.body ty start decl rows check) (by rw [eq]; exact layout.lay)
        fits run nonvar
    intro f' g' x' e' σ' j hit slot cost value
    obtain ⟨i,u,r,q,val,z,level,sub⟩ :=
      hit.computedVisit here plain ty start decl finish held slot (by omega) value
    exact smaller (by omega) sub (by omega) value

/-- The computed branch has the same residual destinations as an
ordinary row. All other overrides use the smaller checked visit in
the environment selected by the translated spread. -/
theorem closeComputed {spread : SExpr} {k : Nat} {v : V} {term : Tm Φ Γ τ}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : k+2 ≤ fuel)
    (smaller : SmallerValues rs Φ (Γ.extend (c.temp "base") τ) c.deeper (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (check : (Check.exprAt d spread (some (.def_ id))).run m = .ok (v,mid))
    (layout : c.lay (.def_ id) = .ok τ)
    (run : trAt (k+1) Φ Γ c τ spread = .ok term) (nonvar : ∀ y, term.e ≠ .var y)
    (other : OtherFields d depth k Φ (Γ.extend (c.temp "base") τ) c.deeper a m fs gs) :
    FieldValues d depth k Φ (Γ.extend (c.temp "base") τ) c.deeper a m fs gs := by
  have held : ComputedBase Γ c d b p args gs s w spread τ fuel :=
    .checked (.atEnd here.body ty start decl rows check) layout fits run nonvar
  apply closeOrdinary other
  intro f g x e σ j site lay cost scan
  obtain ⟨i,u,r,q,val,z,eq,sub⟩ :=
    site.computedVisit here plain ty start decl (.update check) held lay (by omega) scan
  exact smaller (by omega) sub (by omega) scan

/-- Dispatch on the translation of the checked base, after the full
row. Only the computed branch uses the extended scope. -/
theorem scannedLocalSpread {spread : SExpr}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs (some spread)) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m (some spread) mid)
    (names : (fs.map (·.name)).Nodup)
    (shorts : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f)
    (supplied : IndexedRow d (depth-1) (n-2) id Φ Γ c τ a m mid fs gs (some spread)) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs (some spread)) s) τ := by
  obtain ⟨_,ts,rfl,layout,slots⟩ := here.structLayout selected plain ty decl rows finish
  obtain ⟨k,rfl,pass⟩ := structBudget layout scan
  cases finish with
  | update check =>
    have passed := pass.2 _ rfl
    obtain ⟨term,run⟩ := spreadTerm here selected plain fits smaller ty start decl rows check passed
    obtain ⟨simple,computed⟩ := supplied check passed run
    by_cases variableBase : ∃ v, term.e = .var v
    · obtain ⟨v,eq⟩ := variableBase
      exact scannedLocalUpdate here selected plain fits scan smaller ty start decl rows
        (.update check) names shorts (fun _ _ => ⟨term,v,run,eq⟩) (simple ⟨v,eq⟩)
    have nonvar : ∀ v, term.e ≠ .var v := fun v eq => variableBase ⟨v,eq⟩
    exact pass.computedUpdate layout slots (here.baseFrame _).scope rows (.update check)
      names (here.rowShorts selected pass (.record start decl (.update check)) rows shorts) run nonvar
      (closeComputed here plain fits smaller ty start decl rows check layout.lay run nonvar (computed nonvar))

open BodyHistory in
/-- The named fallback can follow an instantiation. Recover its payload
at the final table using the exact checker suffix, including the path write. -/
theorem Visit.namedPayload {t i u cs}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (t,i),u))
    (ctors : (Check.variantCtors t).run u = .ok (cs,u))
    (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
    (note : (Check.noteRes p.span (.ctor t i)).run m = .ok ((),mid)) :
    c.literalCtor t (some (.ctor t i)) = some (i,(cs.getD [])[i]!.fields) := by
  obtain ⟨valid,expect⟩ := here.path.index selected
  have inputs : Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) w := by
    obtain ⟨le,ok⟩ := start.index valid
    exact ⟨ok,Index.Bound.more le expect⟩
  have suffix := rows.tables.trans (((BodyHistory.Pass.Safe.noteRes _ _).tables note).trans
    (here.tables selected))
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  have reg := BodyStmt.Guard.registered history selected
  rw [← here.finalState] at reg
  exact BodyLayout.RecordVisit.payload (c := ⟨c,Thunk.mk fun _ => some b⟩) ctor ctors inputs.1 inputs.2 suffix reg

/-- A named literal may resolve an option constructor in the checker.
The scan rejects that spelling at the expression's recorded type. -/
theorem Visit.namedOwner {t i fields}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (ty : raw = {ty := t})
    (payload : c.literalCtor t (some (.ctor t i)) = some (i,fields)) :
    ∃ id, t = .def_ id := by
  cases t <;> try exact ⟨_,rfl⟩
  case option t =>
    obtain ⟨sc,same,job,_⟩ := contextOf (scanCx c)
    have ok := (job _ _ _).mpr scan
    cases depth with
    | zero => contradiction
    | succ depth =>
      have run : BodyLayout.ValueRun (d+2) b (.mk (.struct p args gs none) s) w after :=
        ⟨result,.inl here.effective⟩
      have active := ((BodyHistory.Pass.step (d+4)).exprAt _ _).progress (b := true) here.effective
      have saved : BodyLayout.Saved sc after s := by
        refine ⟨active.record.trans here.frame.recording,?_,?_⟩
        · rw [same]; exact here.survives selected trivial
        · intro off site _
          rw [same]
          exact here.noShadow selected trivial off site
      have read := run.typedBody here.body (by rw [ty]) saved
      rw [ty] at read
      exact False.elim (BodyLayout.RecordVisit.Issue.rejects (.option read) ok)
  all_goals simp [Cx.literalCtor,Cx.ctorInfo] at payload

open BodyLayout.PathVisit (expectedOwner innerOwner resOwner) in
/-- The scan forbids a clash at a named literal's path. Read back the
actual tag written after its payload fields, at the path span. -/
theorem Visit.namedRead {i u cs}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid)) :
    c.resAtRec c.unit p.span = some (.ctor (.def_ id) i) ∧
      c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,(cs.getD [])[i]!.fields) := by
  have payload := here.namedPayload selected start ctor ctors rows note
  obtain ⟨sc,same,job,_⟩ := contextOf (scanCx c)
  have ok := (job _ _ _).mpr scan
  cases depth with
  | zero => contradiction
  | succ depth =>
    have read : BodyLimits.typed sc s = some (.def_ id) := by
      rw [BodyLimits.typed,same]
      change c.tyAtRec c.unit s = _
      have hit := here.readDef selected trivial ty
      rw [Cx.checkTy] at hit
      split at hit <;> cases hit
      assumption
    have variant : BodyLayout.RecordVisit.direct sc (.def_ id) = none := by
      simp only [BodyLayout.RecordVisit.direct,same]
      change (match c.st.types[id]? with
        | some {kind := .struct fs, ..} => some fs
        | _ => none) = none
      cases slot : c.st.types[id]? with
      | none => rfl
      | some item =>
        obtain ⟨name,kind⟩ := item
        cases kind <;> try rfl
        simp [Cx.literalCtor,Cx.ctorInfo,slot] at payload
    have clean : BodyLimits.Failure.resolutionClash sc p.span = false := by
      apply Bool.eq_false_iff.mpr
      intro clash
      exact BodyLayout.RecordVisit.Issue.rejects (.lookup read (.conflict variant clash)) ok
    rw [same] at clean
    have pre := start.progress.trans
      ((((BodyHistory.Pass.step d).resolveCtorAt _ _).progress ctor).trans rows.progress)
    obtain ⟨_,inner,meet⟩ := here.recorded
    have hit := here.writtenAt selected trivial pre note (here.during selected)
      ((expectedOwner meet).trans ((innerOwner here.body inner).trans (resOwner note))) clean
    exact ⟨hit,by rwa [hit]⟩

/-- Read the declaration at the very index selected by the named
literal. The field row is the only translation left to supply. -/
theorem Visit.namedLayout {i : Nat}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw.ty = .def_ id)
    (recorded : c.resAtRec c.unit p.span = some (.ctor (.def_ id) i))
    (lookup : c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,fs)) :
    (fs.map (·.name)).Nodup ∧
    ∃ ts, fs.mapM (c.lay ·.ty) = .ok ts ∧ BodyStmt.Guard.Layouts c (fs.map (·.ty)) ts ∧
      ∀ {k xs}, Families.Records.Row k c gs (Φ := Φ) (Δ := Γ) (ts := ts) none 0 fs ts xs →
        BodyExpr.Ready (k+2) Φ Γ c (.mk (.struct p args gs none) s) τ := by
  have row : ∃ owner ctors ctor, c.st.types[id]? = some ⟨owner,.variant ctors⟩ ∧
      ctors[i]? = some ctor ∧ ctor.fields = fs := by
    rw [recorded] at lookup
    cases decl : c.st.types[id]? with
    | none => simp [Cx.literalCtor,Cx.ctorInfo,decl] at lookup
    | some item =>
      obtain ⟨name,kind⟩ := item
      cases kind <;> simp [Cx.literalCtor,Cx.ctorInfo,decl,guard,pure,Except.pure] at lookup
      rename_i ctors
      cases hit : ctors[i]? with
      | none => simp [hit] at lookup
      | some ctor =>
        refine ⟨name,ctors,ctor,rfl,hit,?_⟩
        simpa [List.getElem?_map,hit] using lookup
  obtain ⟨name,ctors,ctor,decl,index,rfl⟩ := row
  refine ⟨here.publications.variant decl _ (List.mem_of_getElem? index),?_⟩
  have table : c.ctorInfo (.def_ id) = .ok (BodyStmt.Guard.rows ctors) := by
    rw [Cx.ctorInfo,decl]; rfl
  have clear : c.st.opaqueTys = [] := by
    obtain ⟨_,_,hc⟩ := here.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory hc
    rw [here.finalState]
    exact BodyHistory.Pass.noOpaque history
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some τ := by
    rw [here.finalState,← ty]; exact here.rawLayout
  obtain ⟨pts,rfl,types,all⟩ := flatLayouts clear table layout
  have atTag : (BodyStmt.Guard.rows ctors)[i]? = some (ctor.name,ctor.fields) := by
    rw [BodyStmt.Guard.rows,List.getElem?_map,index]; rfl
  obtain ⟨ts,fields,_,slots⟩ := all _ i (List.mk_mem_zipIdx_iff_getElem?.mpr atTag)
  refine ⟨ts,fields,slots,?_⟩
  intro k xs values
  obtain ⟨term,hit⟩ := namedVariant (p := p) args plain (here.readDef selected trivial ty)
    (by rw [Cx.lay,layout]; rfl) decl recorded index types fields values
  exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) ⟨term,hit⟩

/-- Only supplied shorthand fields need a local or free name. -/
def DirectRow (b : St) (c : Cx) (fs : List Check.Field) (gs : Entries) : Prop :=
  AllExplicit gs ∨
    ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f

/-- A failed direct row identifies a supplied shorthand. In the free
case, an actual action prefix must account for the translator local. -/
theorem Visit.rowObstruction
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (failed : ¬ DirectRow b c fs gs) :
    ∃ f ∈ fs, ∃ x, gs.find? (·.1.text == f.name) = some (x,none) ∧
      ((BodyBindings.visible b f.name = none ∧ LocalConflict rs f.name) ∨
       (BodyBindings.visible b f.name ≠ none ∧ ¬ LocalShort b f)) := by
  apply Classical.byContradiction
  intro no
  apply failed
  right
  intro f x mem found
  by_cases absent : BodyBindings.visible b f.name = none
  · right
    refine ⟨absent,Classical.byContradiction fun hit => ?_⟩
    exact no ⟨f,mem,x,found,.inl ⟨absent,here.path.localConflict selected absent hit⟩⟩
  left
  exact Classical.byContradiction fun bad => no ⟨f,mem,x,found,.inr ⟨absent,bad⟩⟩

/-- Classify a row using facts only at supplied shorthands. The
fallback lookup is needed just for a free internal action spelling. -/
theorem Visit.directRow
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (locals : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) →
      BodyBindings.visible b f.name ≠ none → LocalShort b f)
    (step : ∀ {f : Check.Field} {x}, f ∈ fs →
      gs.find? (·.1.text == f.name) = some (x,none) →
      BodyBindings.visible b f.name = none → f.name = "(step)" → c.locals.lookup f.name = none) :
    DirectRow b c fs gs := by
  right
  intro f x mem found
  by_cases absent : BodyBindings.visible b f.name = none
  · by_cases alias : f.name = "(step)"
    · exact .inr ⟨absent,step mem found absent alias⟩
    exact here.freeShort selected absent alias
  exact .inl (locals mem found absent)

/-- The checked payload row is consumed in declaration order. A written
entry uses its exact position in the source list, including when a
shorthand or another nested expression precedes it. -/
theorem Visit.namedReady {u i cs}
    (here : Visit rs (d+2) b (.mk (.struct p args gs none) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs none) s)))
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : RowChecks d (cs.getD [])[i]!.fields u gs m)
    (complete : CompleteRow (cs.getD [])[i]!.fields gs)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid))
    (direct : DirectRow b c (cs.getD [])[i]!.fields gs) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs none) s) τ := by
  obtain ⟨read,lookup⟩ := here.namedRead selected scan ty start ctor ctors rows note
  obtain ⟨names,ts,fields,slots,finish⟩ := here.namedLayout (Φ := Φ) selected plain ty read lookup
  obtain ⟨k,rfl,pass⟩ := namedBudget plain (here.readDef selected trivial ty) lookup scan
  have route : FieldRoute d b p args gs w id none (cs.getD [])[i]!.fields u m mid :=
    .named start ctor ctors complete note
  have other : OtherFields d (depth-1) k Φ Γ c u m (cs.getD [])[i]!.fields gs :=
    here.indexedOther (depth := depth-1) selected plain fits smaller ty route names
  have children : FieldValues d (depth-1) k Φ Γ c u m (cs.getD [])[i]!.fields gs :=
    closeWritten here plain fits smaller ty route other
  obtain ⟨xs,written⟩ := pass.checkedRow (id := id) (term := (none : Option (Tm Φ Γ (Front.tupTy ts))))
    fields slots here.frame.scope rows (.whole complete) rfl children names
      (here.rowShorts selected pass route rows (by
        intro f x mem found
        rcases direct with all | shorts
        · exact (all x (List.mem_of_find?_eq_some found)).elim
        exact shorts mem found))
  exact finish written

/-- Direct rows consume smaller values. Other shorthands and named
payloads retain the actual constructor choice and final checker state. -/
structure StructInputs (d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (b : St) (p : _root_.Surface.Path) (args : List TypeExpr) (gs : Entries)
    (base : Option SExpr) (s : Span) (w : Option Check.Ty) (raw : V) (mid : St) : Prop where
  record : ∀ {a id fs m}, raw = {ty := .def_ id} → RowStart d p args b a →
    a.types[id]!.kind = .struct fs → RowChecks d fs a gs m → RowFinish d id fs gs m base mid →
    (gs.map (·.1.text)).Nodup → a.body = b.body → a.within = b.within →
    ¬DirectRow b c fs gs → BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ
  variant : ∀ {a id i u cs m}, base = none → raw = {ty := .def_ id} → RowStart d p args b a →
    (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u) →
    (Check.variantCtors (.def_ id)).run u = .ok (cs,u) → RowChecks d (cs.getD [])[i]!.fields u gs m →
    CompleteRow (cs.getD [])[i]!.fields gs → (gs.map (·.1.text)).Nodup →
    (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid) →
    c.resAtRec c.unit p.span = some (.ctor (.def_ id) i) →
    c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,(cs.getD [])[i]!.fields) →
    ¬ DirectRow b c (cs.getD [])[i]!.fields gs →
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ

theorem scannedStruct
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (inputs : StructInputs d n Φ Γ c τ b p args gs base s w raw mid) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ := by
  have run := here.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨construction,unique⟩ := structChecks run
  cases construction with
  | @record a id fs m _ _ start decl rows finish =>
    by_cases direct : DirectRow b c fs gs
    case neg => exact inputs.record rfl start decl rows finish unique start.scope.1 start.scope.2 direct
    have supplied := here.indexedFields selected plain fits scan smaller rfl start decl rows finish
    rcases direct with explicit | shorts
    · refine scannedExplicit here selected plain scan rfl start decl rows finish explicit ?_
      intro _ _
      have close := closeWritten (depth := depth-1) here plain fits smaller rfl (.record start decl finish)
      cases base with
      | none =>
        intro f g x e σ site layout
        exact close supplied site layout
      | some e =>
        intro v check passed
        obtain ⟨_,_,eq,layout,_⟩ := here.structLayout selected plain rfl decl rows finish
        obtain ⟨_,cost,_⟩ := structBudget layout scan
        obtain ⟨term,run⟩ := spreadTerm here selected plain (by omega : n-2+2 ≤ fuel)
          smaller rfl start decl rows check passed
        obtain ⟨simple,computed⟩ := supplied check passed run
        refine ⟨term,run,fun isVar => close (simple isVar),?_⟩
        intro nonvar f g x rhs σ site fieldLayout
        have lay : c.lay (.def_ id) = .ok τ := by rw [eq]; exact layout.lay
        exact closeComputed here plain (by omega : n-2+2 ≤ fuel) smaller rfl start decl rows
          check lay run nonvar (computed nonvar) site fieldLayout
    obtain ⟨_,_,_,layout,_⟩ := here.structLayout selected plain rfl decl rows finish
    have names := (here.publications.record layout.decl).names
    cases finish with
    | whole full =>
      exact scannedLocalRow here selected plain fits scan smaller rfl start decl rows
        full names shorts supplied
    | update check =>
      exact scannedLocalSpread here selected plain fits scan smaller rfl start decl rows
        (.update check) names shorts supplied
  | @variant a t i u cs m _ start ctor ctors rows complete note =>
    have payload := here.namedPayload selected start ctor ctors rows note
    obtain ⟨id,rfl⟩ := here.namedOwner selected scan rfl payload
    by_cases direct : DirectRow b c (cs.getD [])[i]!.fields gs
    · exact here.namedReady selected plain fits scan smaller rfl start ctor ctors rows complete
        note direct
    obtain ⟨read,lookup⟩ := here.namedRead selected scan rfl start ctor ctors rows note
    exact inputs.variant rfl rfl start ctor ctors rows complete unique note read lookup direct

/-- An inferred specialization has the same origin at the end of the
checked history. The expected type at the visit supplies the bound
for the row before any part of the expression runs. -/
theorem Visit.expectedOrigin {key}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (want : w = some (.def_ id))
    (source : (b.monoOrigin.get? id).map Prod.fst = some key) :
    ∃ tys, c.st.monoOrigin.get? id = some (key,tys) := by
  have expected := (here.path.index selected).2
  rw [want] at expected
  have bounded : id < b.types.size := by
    have valid : BodyHistory.Index.Nominal (BodyHistory.Index.extent b) (.def_ id) :=
      BodyHistory.Index.Good.unsome expected
    cases valid with
    | single lt => exact lt
    | scalar bad => contradiction
  have before := ((BodyHistory.Pass.step (d+2)).exprAt _ _).tables here.effective
  rw [(before.trans (here.following selected).toTables).origin _ bounded]
  obtain ⟨⟨name,tys⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp source
  exact ⟨tys,hit⟩

/-- An ordinary registration certifies the final row independently
of how this expression referred to it, including through Self. -/
theorem Visit.registeredNames {name key}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (hit : b.names.get? key = some (.def_ id))
    (row : c.st.types[id]? = some ⟨name,.struct fs⟩) : (fs.map (·.name)).Nodup := by
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  have before := ((BodyHistory.Pass.step (d+2)).exprAt _ _).tables here.effective
  have same := (before.trans (here.following selected).toTables).names
  rw [here.finalState] at row same
  exact ordinaryNames history (key := key) (by rwa [same]) row

/-- The final row identifies an ordinary struct, even for an inferred
or cached instance. No negative constructor lookup is required. -/
theorem Visit.recordInputs {name}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (ty : raw.ty = .def_ id) (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (direct : DirectRow b c fs gs) :
    StructInputs d n Φ Γ c τ b p args gs base s w raw mid := by
  constructor
  · intro a j fields m tag _ row rows finish _ _ _ bad
    rw [tag] at ty
    cases ty
    obtain ⟨_,_,_,layout,_⟩ := here.structLayout selected plain (by rw [tag]) row rows finish
    have same := layout.decl
    rw [decl] at same
    cases same
    exact (bad direct).elim
  · intro a j i u cs m _ tag _ _ _ _ _ _ _ read lookup _
    rw [read] at lookup
    rw [tag] at ty
    cases ty
    simp [Cx.literalCtor,Cx.ctorInfo,decl] at lookup

/-- A spread excludes the constructor branch. The only additional
input for mixed updates is the interpretation of shorthand paths. -/
theorem Visit.updateInputs {spread : SExpr}
    (here : Visit rs (d+2) b (.mk (.struct p args gs (some spread)) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (shorts : ∀ {id name fs}, raw.ty = .def_ id →
      c.st.types[id]? = some ⟨name,.struct fs⟩ → ∀ {f : Check.Field} {x}, f ∈ fs →
        gs.find? (·.1.text == f.name) = some (x,none) → DirectShort b c f) :
    StructInputs d n Φ Γ c τ b p args gs (some spread) s w raw mid := by
  constructor
  · intro a id fs m ty start decl rows finish _ _ _ bad
    have tag : raw.ty = .def_ id := congrArg Check.V.ty ty
    obtain ⟨_,_,_,layout,_⟩ := here.structLayout selected plain tag decl rows finish
    exact (bad (.inr (shorts tag layout.decl))).elim
  · intro _ _ _ _ _ _ absent
    contradiction

/-- Written fields suffice for a record, an update or a named payload.
The checker and scan determine the branch and the declaration. -/
theorem Visit.explicitLiteral
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s)
      w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (written : AllExplicit gs) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ := by
  refine scannedStruct here selected plain fits scan smaller ?_
  constructor <;> intros <;> rename_i bad <;> exact (bad (.inl written)).elim

/-- The visit and final declaration determine whether the shorthand and
written field rules cover the entire row, including inherited fields. -/
def DirectStruct (b : St) (c : Cx) (r : V) (gs : Entries) : Prop :=
  ∃ id name fs, r.ty = .def_ id ∧ c.st.types[id]? = some ⟨name,.struct fs⟩ ∧
    DirectRow b c fs gs

/-- A direct payload is selected by the recorded path and raw type.
This also excludes the ordinary record branch without a fresh lookup. -/
def DirectPayload (b : St) (c : Cx) (r : V) (p : _root_.Surface.Path) (gs : Entries) : Prop :=
  ∃ i fs, c.literalCtor r.ty (c.resAtRec c.unit p.span) = some (i,fs) ∧ DirectRow b c fs gs

theorem Visit.payloadInputs
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none)
    (direct : DirectPayload b c raw p gs) :
    StructInputs d n Φ Γ c τ b p args gs base s w raw mid := by
  obtain ⟨i,fs,hit,fields⟩ := direct
  constructor
  · intro a id decls m tag _ row rows finish _ _ _ _
    obtain ⟨_,_,_,layout,_⟩ := here.structLayout selected plain (congrArg Check.V.ty tag) row rows finish
    rw [tag] at hit
    simp [Cx.literalCtor,Cx.ctorInfo,layout.decl] at hit
    split at hit <;> simp at hit
  · intro a id j u cs m _ tag _ _ _ _ _ _ _ _ lookup bad
    rw [tag] at hit
    change c.literalCtor (.def_ id) _ = _ at hit
    rw [lookup] at hit
    cases hit
    exact (bad fields).elim

/-- Open obligations at actual visits. In particular, neither branch
strategy takes a translation of a match or its scrutinee as input. -/
structure ScanCases (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) : Prop where
  meet : ∀ {Γ c d b e w r m v z f τ depth n},
    Visit rs (d+1) b e w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value e) → c.wantAtRec c.unit e.sp ≠ none →
    SmallerValues rs Φ Γ c d → BodyExpr.Ready n Φ Γ c e τ
  other : ∀ {Γ c d b e w r m v z f τ depth n},
    Visit rs (d+1) b e w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value e) → c.wantAtRec c.unit e.sp = none →
    OtherValue b c e.k → SmallerValues rs Φ Γ c d → BodyExpr.Ready n Φ Γ c e τ
  rows : ∀ {Γ c d b p args gs base s w r m v z f τ depth n},
    Visit rs (d+2) b (.mk (.struct p args gs base) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)) →
    c.wantAtRec c.unit s = none → SmallerValues rs Φ Γ c (d+1) →
    ¬ DirectStruct b c r gs → ¬ DirectPayload b c r p gs → ¬ AllExplicit gs →
    StructInputs d n Φ Γ c τ b p args gs base s w r m
  derived : ∀ {Γ c d b e field s w r m v z f τ depth n id key σ},
    Visit rs (d+1) b (.mk (.field e field) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.field e field) s)) → c.wantAtRec c.unit s = none →
    1 < n → DerivedSite c d b e field r m (depth-1) (n-1) id key σ →
    SmallerValues rs Φ Γ c d → PendingCall Φ Γ c b (n-1) id e field key σ τ
  arms : ∀ {Γ c d b e xs s w r m v z f τ depth n},
    Visit rs (d+1) b (.mk (.match_ e xs) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.match_ e xs) s)) → c.wantAtRec c.unit s = none →
    ValuePayloadChildren Φ Γ c st b d e xs w τ depth n (PendingArm Φ τ) ∧
    OrderedValueChildren Φ Γ c st b d e xs w τ depth n (PendingArm Φ τ)

/-- Quantify the target environment inside the checker-depth induction.
A computed spread can now use the same induction hypothesis at a
smaller visit under its base binding. -/
theorem ScanCases.translate (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel) (scan : Scanned depth (scanCx c) n (.value e)) :
    BodyExpr.Ready n Φ Γ c e τ := by
  refine bodyInduction selected here.body (fun i a x t p u => ∀ Γ c y z f σ depth n,
    Visit rs i a x t p u y z f Γ c σ → n ≤ f →
    Scanned depth (scanCx c) n (.value x) → BodyExpr.Ready n Φ Γ c x σ)
    ?_ Γ c result after fuel τ depth n here fits scan
  intro j a kind sp t p u checked _ ih Γ c y z f σ h k visit room test
  have go : ∀ {Δ cx}, SmallerValues rs Φ Δ cx j := by
    intro Δ cx i b x w r m v last pathFuel target depth n le sub limit passed
    exact ih i le b x w r m sub.body Δ cx v last pathFuel target depth n sub limit passed
  by_cases guard : ∃ a xs, kind = .guardedMatch a xs
  · obtain ⟨a,xs,rfl⟩ := guard
    exact False.elim test.notGuarded
  by_cases plain : c.wantAtRec c.unit sp = none
  case neg => exact laws.meet visit room test plain go
  cases kind <;> try exact laws.other visit room test plain trivial go
  case guardedMatch => exact False.elim (guard ⟨_,_,rfl⟩)
  case bool => exact scannedBool visit test plain
  case selfValue => exact scannedSelf visit test plain
  case genericPath => exact scannedGeneric selected visit test plain
  case path =>
    exact scannedPath selected visit test plain fun unseen reads =>
      laws.other visit room test plain ⟨unseen,reads⟩ go
  case struct path args gs base =>
    cases j with
    | zero =>
      rw [Check.exprBodyAt.eq_def] at checked
      dsimp only [Expr.k] at checked
      rw [Check.structExprAt] at checked
      contradiction
    | succ d =>
      by_cases direct : DirectStruct a c p gs
      · obtain ⟨_,_,_,ty,decl,fields⟩ := direct
        exact scannedStruct visit selected plain room test go
          (visit.recordInputs selected plain ty decl fields)
      by_cases payload : DirectPayload a c p path gs
      · exact scannedStruct visit selected plain room test go
          (visit.payloadInputs selected plain payload)
      by_cases written : AllExplicit gs
      · exact visit.explicitLiteral selected plain room test go written
      · exact scannedStruct visit selected plain room test go
          (laws.rows visit room test plain go direct payload written)
  case field =>
    refine scannedField selected visit room test plain ?_ ?_
    · intro run
      refine scannedDerived selected visit test plain run ?_
      intro id key σ enough site
      exact site.finish selected visit (laws.derived visit room test plain enough site go)
    intro _ i r m v τ eq sub child
    exact go (by omega) sub (by omega) child
  case component =>
    refine scannedComponent selected visit room test plain ?_
    intro _ i r m v τ eq sub child
    exact go (by omega) sub (by omega) child
  case tuple =>
    refine scannedTuple visit room test plain tuplePrefixScope ?_
    intro i b e w r m v last τ k pathFuel _ eq _ fits sub child
    exact (go (by omega) sub fits child).1
  case match_ =>
    obtain ⟨payload,ordered⟩ := laws.arms visit room test plain
    apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    refine scannedValueMatch selected visit room test plain ?_
      (closePayloadArms payload) (closeOrderedArms ordered)
    intro _ i r m v last τ eq sub child
    exact (go (by omega) sub (by omega) child).1

/-- Start at a selected site, without a local scan or fuel equality
from the caller. An annotated let can spend two units before tr. -/
theorem ScanCases.atValue (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (regular : BodyLimits.Failure.immediate c e = false)
    (unbound : BodyLimits.Failure.boundKey c e = none) :
    ∃ depth n, (fuel = n ∨ fuel = n+2) ∧ Scanned depth (scanCx c) n (.value e) ∧
      BodyExpr.Ready n Φ Γ c e τ := by
  obtain ⟨depth,n,cost,scan⟩ := here.path.scanned selected regular unbound
  exact ⟨depth,n,cost,scan,laws.translate selected here (by omega) scan⟩

theorem ScanCases.atMatch {xs : Arms} (laws : ScanCases rs Φ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ) :
    ∃ depth n, (fuel = n ∨ fuel = n+2) ∧
      Scanned depth (scanCx c) n (.value (.mk (.match_ e xs) s)) ∧
      BodyExpr.Ready n Φ Γ c (.mk (.match_ e xs) s) τ := by
  apply laws.atValue selected here _ rfl
  simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
  split <;> first | contradiction | rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
