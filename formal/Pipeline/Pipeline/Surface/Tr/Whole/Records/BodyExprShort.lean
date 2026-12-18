import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordShortSlot

/-! F0019, #440. Shorthand fields are checked in source order, then
read in declaration order. Only the enclosing literal is an expression
visit, and that visit can end at the inner check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V Res)
open BodyHistory.Pass (Progress step ResFrame)
open BodyLayout.PathVisit (owner exprOwner resOwner inactiveOwner constOwner)
open BodyRecords (RowChecks FieldRoute)
open Families.Records (Entries)

variable {st b mid z a m u v : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty} {w : Option Check.Ty}
  {raw result : V} {d n k depth id : Nat} {s : Span} {p : _root_.Surface.Path}
  {args : List TypeExpr} {gs : Entries} {base : Option SExpr} {fs : List Check.Field}

/-- The body endpoint suffices for nested writes, independently of
whether the enclosing visit goes on to apply expectedV. -/
theorem BodyUse.nameWrite {e : SExpr} {pos : Span} {r : Res}
    (here : BodyUse rs d b e w raw mid result z n Φ Γ c τ)
    (pre : Progress true b u) (note : (Check.noteRes pos r).run u = .ok ((),v))
    (post : Progress true v mid) (mode : owner mid = owner u)
    (clean : BodyLimits.Failure.resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have body := here.finish.body
  have later := here.path.afterExit here.selected body
  rw [← here.finalState] at later
  have same := Prod.mk.inj mode
  have own := ((Lexical.step d).exprBodyAt _ _).run body
  have key := same.1.symm.trans (own.2.trans here.owner)
  have active := pre.record.trans here.recording
  have unit := pre.cur.trans here.unit
  refine BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => some b⟩)
    (sp := pos) (a := u) ?_ (fun off =>
      here.path.anchored.noShadow here.path here.selected body (same.2.trans off) _) clean
  rw [← unit]
  have rest := post.resolutions.trans later.resolutions
  split
  · exact (ResFrame.specialized note active (by assumption) key).later rest
  · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later rest

/-- Only the suffix following the shorthand and the optional spread
or constructor tag must preserve its owner. -/
theorem rowSuffix {rest : Entries}
    (later : RowChecks d fs v rest m)
    (route : FieldRoute d b p args gs w id base fs a m mid) :
    Progress true v mid ∧ owner mid = owner v := by
  have unchanged : owner m = owner v := by
    clear route
    induction later with
    | nil => rfl
    | cons _ checked _ ih =>
      cases checked with
      | explicit run => exact ih.trans (exprOwner run)
      | shorthand run _ =>
        exact ih.trans (inactiveOwner fun {focus} _ h =>
          (((BodyHistory.Slots.step d).pathExprAt (k := focus) _ _ trivial) h run).1)
  cases route with
  | record _ _ finish =>
    cases finish with
    | whole => exact ⟨later.progress,unchanged⟩
    | update run =>
      exact ⟨later.progress.trans (((step d).exprAt _ _).progress run),
        (exprOwner run).trans unchanged⟩
  | named _ _ _ _ note =>
    exact ⟨later.progress.trans ((BodyHistory.Pass.Safe.noteRes _ _).progress note),
      (resOwner note).trans unchanged⟩

/-- Follow a field-name write past a possible constant lookup, all
later field checks, and the final action of the chosen route. -/
theorem BodyUse.shortWrite {pre rest : Entries} {x : Ident} {start stop : St} {r : Res}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (position : gs = pre ++ (x,none)::rest)
    (earlier : RowChecks d fs a pre u) (later : RowChecks d fs v rest m)
    (before : Progress true u start)
    (note : (Check.noteRes x.span r).run start = .ok ((),stop))
    (post : Progress true stop v) (mode : owner v = owner start) :
    c.resAtRec c.unit x.span = some r := by
  have mem : (x,none) ∈ gs := by rw [position]; simp
  obtain ⟨suffix,same⟩ := rowSuffix later route
  exact here.nameWrite (route.before.1.trans (earlier.progress.trans before)) note
    (post.trans suffix) (same.trans mode) (scan.shortResolution mem).1

/-- Global names point into the prefix already allocated on entry.
Later specializations cannot supply a missing constructor there. -/
theorem BodyUse.entryRegistry {e : SExpr}
    (here : BodyUse rs d b e w raw mid result z n Φ Γ c τ) :
    BodyStmt.Guard.Registry b := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  have ready := (here.path.facts here.selected).toGlobalCtors
  intro key idx j hit
  rw [ready.globals] at hit
  obtain ⟨cs,item,row,slot⟩ := BodyStmt.Guard.registered h here.selected key idx j hit
  have same := (ready.listed idx (.inr ⟨key,_,j,hit,by simp⟩)).2
  refine ⟨cs,item,?_,slot⟩
  simpa only [BodyStmt.Guard.variants,getElem!_def,same] using row

/-- Classify the source at the checked field position. No receiver
exception is needed here. The declaration-order reader uses the
visible local first and handles the receiver in the same branch. -/
theorem BodyUse.shortSources
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (free : BodyRecords.ReflectsLocals b c) :
    BodyRecords.ShortSources b c fs gs := by
  intro f x σ first found layout
  have test := List.find?_some found
  have name : x.text = f.name := eq_of_beq test
  have mem := List.mem_of_find?_eq_some found
  have allowed := (scan.shortResolution mem).2
  obtain ⟨pre,rest,pos⟩ := List.mem_iff_append.mp mem
  rw [pos] at rows
  obtain ⟨u,g,v,earlier,decl,checked,later⟩ := rows.atField
  rw [name,first] at decl
  cases decl
  have body := (earlier.scope (BodyRecords.fieldScopes d pre)).1.trans route.before.2.1
  cases checked with
  | @shorthand val _ path accepted =>
    cases visible : BodyBindings.visible b f.name with
    | some pair =>
      obtain ⟨t,info⟩ := pair
      have read : BodyBindings.visible u x.text = some (t,info) := by
        rw [name,BodyBindings.visible,body]; exact visible
      obtain ⟨ty,note⟩ := BodyRecords.localPathRun (x := x) rfl read path
      have hit := here.shortWrite scan route pos earlier later (.refl _) note (.refl _) (resOwner note)
      rw [name] at hit
      rw [ty] at accepted
      exact .inl ⟨_,_,visible,accepted,hit⟩
    | none =>
      have registry := BodyRecords.registryLater here.entryRegistry
        ((route.before.1.tables rfl).trans earlier.tables)
      cases d with
      | zero => rw [Check.pathExprAt] at path; contradiction
      | succ d =>
        rcases BodyRecords.pathAlternatives registry path with localHit | other | ctor
        · obtain ⟨_,_,_,seg,seen⟩ := localHit
          cases List.cons.inj seg |>.1
          rw [body,name] at seen
          exact nomatch visible.symm.trans seen
        · rcases other with ⟨_,_,_,note,run⟩ | ⟨_,_,_,note⟩
          · have hit := here.shortWrite scan route pos earlier later (.refl _) note
              (((step d).constTyAt _ _).progress run) ((constOwner run).trans (resOwner note))
            simp [hit] at allowed
          have hit := here.shortWrite scan route pos earlier later (.refl _) note (.refl _) (resOwner note)
          simp [hit] at allowed
        obtain ⟨_,_,_,_,before,row,index,note⟩ := ctor
        have hit := here.shortWrite scan route pos earlier later before note (.refl _) (resOwner note)
        have tail := (BodyHistory.Pass.Safe.noteRes _ _).progress (b := true) note
        have final := here.path.afterExit here.selected here.finish.body
        have clear := here.path.noOpaque
        rw [← here.finalState] at final clear
        have tables := (tail.trans (rowSuffix later route).1).tables rfl
        have lay : Front.lay c.st Front.layDepth val.ty = some σ := by
          rw [compatibleLayout accepted]
          rw [Cx.lay] at layout
          split at layout <;> cases layout
          assumption
        obtain ⟨pts,types⟩ := BodyRecords.nullarySlot clear (tables.trans final.toTables) row index lay
        exact .inr ⟨_,_,pts,free _ visible,hit,types⟩

/-- Use the records lane's declaration-order reader in either target
scope. The source checker positions are identical for both scopes. -/
theorem BodyUse.orderedFields {Δ : TyEnv} {cx : Cx} {ts : List Ty}
    {term : Option (Tm Φ Δ (Front.tupTy ts))}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result z n Φ Γ c τ)
    (scan : BodyRecords.RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (free : BodyRecords.ReflectsLocals b c)
    (scope : (cx = c ∧ Δ = Γ) ∨
      (∃ x, base = some x ∧ cx = c.deeper ∧ Δ = Γ.extend (c.temp "base") τ))
    (mapped : fs.mapM (c.lay ·.ty) = .ok ts) (names : (fs.map (·.name)).Nodup)
    (spread : term.isSome = base.isSome)
    (children : BodyRecords.FieldValues d depth k Φ Δ cx a m fs gs) :
    ∃ xs, trFields (k+1) Φ Δ cx fs ts gs term = .ok xs ∧ xs.map (·.ty) = ts := by
  have shorts : BodyRecords.ShortSources b c fs gs := here.shortSources scan route rows free
  have finish : ∃ last, BodyRecords.RowFinish d id fs gs m base last := by
    cases route with
    | record _ _ done => exact ⟨_,done⟩
    | named _ _ _ complete _ => exact ⟨_,.whole complete⟩
  obtain ⟨_,done⟩ := finish
  rcases scope with ⟨rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩
  · exact scan.orderedRow mapped here.scope rows done spread children names shorts
  have deeper : BodyRecords.RecordScan depth k c.deeper fs gs base := scan
  exact deeper.orderedRow mapped (here.toFrame.temporary here.path.baseSpace).scope
    rows done spread children names (fun first found lay => (shorts first found lay).deeper)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
