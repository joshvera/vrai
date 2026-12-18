import Pipeline.Surface.Tr.Whole.Records.BodyRecordInduction
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNameHead

/-! F0019, #440. Resolve shorthand fields under the scope and name
tables of the recorded value visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Families.Records (Entries)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {s : Span} {p : _root_.Surface.Path} {args : List TypeExpr}
  {gs : Entries} {fs : List Check.Field} {base : Option SExpr}

/-- A free shorthand always takes the constructor branch of a direct
row. The only remaining obstructions are visible receiver spellings
and fields with a Nat destination, including nested conversions. -/
theorem Visit.uncoveredShort
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (failed : ¬ DirectRow b c fs gs) :
    ∃ f ∈ fs, ∃ x t info, gs.find? (·.1.text == f.name) = some (x,none) ∧
      BodyBindings.visible b f.name = some (t,info) ∧
      (f.name = "self" ∨ mentionsNat f.ty = true) := by
  obtain ⟨f,mem,x,found,free | ⟨localHit,bad⟩⟩ := here.rowObstruction selected failed
  · obtain ⟨_,_,hc⟩ := here.checked
    exact (noLocalConflict hc selected here.clear free.2).elim
  obtain ⟨⟨t,info⟩,hit⟩ := Option.ne_none_iff_exists'.mp localHit
  refine ⟨f,mem,x,t,info,found,hit,?_⟩
  by_cases receiver : f.name = "self"
  · exact .inl receiver
  right
  cases plain : mentionsNat f.ty with
  | true => rfl
  | false =>
    exfalso
    have ne : f.ty ≠ .nat := by intro eq; rw [eq,mentionsNat] at plain; contradiction
    refine bad ⟨⟨_,_,hit⟩,receiver,by simp [natNested,plain],?_⟩
    generalize f.ty = ty at ne ⊢
    cases ty <;> first | rfl | exact (ne rfl).elim

variable {x : Ident} {f : Check.Field} {k : Nat}

/-- The shorthand scan compares the type recorded at the identifier
with the declaration, even when the whole record has a different span. -/
theorem RecordScan.shortParts {name : String}
    (scan : RecordScan depth k c fs gs base) (mem : (x,none) ∈ gs)
    (first : fs.find? (·.name == x.text) = some f)
    (hit : c.resAtRec c.unit x.span = some (.local_ name))
    (nested : natNested f.ty = true) (layout : c.lay f.ty = .ok τ) :
    ∃ src, c.tyAtRec c.unit x.span = some src ∧ PartsAt c 64 src f.ty τ := by
  obtain ⟨sc,same,_,all⟩ := scan.1
  have pass := all _ mem
  have read : BodyLimits.resolved sc x.span = some (.local_ name) := by
    rw [BodyLimits.resolved,same]; exact hit
  have clean := (scan.shortResolution mem).1
  rw [← same] at clean
  open BodyLayout in
    simp only [RecordVisit.row,first,RecordVisit.shorthand,PathVisit.resolutionRun,clean,
      Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,read,nested] at pass
  cases source : BodyLimits.typed sc x.span with
  | none => rw [source] at pass; contradiction
  | some src =>
    rw [source] at pass
    refine ⟨src,?_,PartsAt.ofScan (sc := sc) (s := x.span) pass ?_⟩
    · rw [BodyLimits.typed,same] at source
      exact source
    rw [Cx.lay] at layout
    split at layout <;> cases layout
    assumption

/-- The local read shared by the shadowing and receiver branches
of trFields. The singleton row control checks definitional agreement. -/
def shortRead (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (x : Ident) (f : Check.Field)
    (τ : Ty) (v : Var) : E (STm Φ Γ) := do
  if natNested f.ty then
    let some src := c.tyAtRec c.unit x.span | natNestedErr
    return ⟨τ, ← (← natMeet c src f.ty ⟨τ, ← varAt v τ⟩).tm.at? τ "a field with Nat inside"⟩
  if ← natDest f.ty then
    return ⟨τ, ← (← toNat (c.temp "n") (← varAt v .int)).at? τ "a Nat"⟩
  return ⟨τ, ← varAt v τ⟩

theorem RecordScan.readVar {name : String} {v : Var}
    (scan : RecordScan depth k c fs gs base) (mem : (x,none) ∈ gs)
    (first : fs.find? (·.name == x.text) = some f)
    (hit : c.resAtRec c.unit x.span = some (.local_ name))
    (layout : c.lay f.ty = .ok τ) (bound : Γ v = some τ) :
    ∃ a, shortRead Φ Γ c x f τ v = .ok ⟨τ,a⟩ := by
  obtain ⟨term,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) bound
  unfold shortRead
  cases nested : natNested f.ty with
  | true =>
    obtain ⟨src,source,parts⟩ := scan.shortParts mem first hit nested layout
    obtain ⟨a,ok⟩ := parts.meet term
    exact ⟨a,by simp [source,read,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
  | false =>
    by_cases nat : f.ty = .nat
    · rw [nat] at layout
      change Except.ok (ε := String) Ty.int = .ok τ at layout
      cases layout
      obtain ⟨y,temp⟩ := freshRead (Φ := Φ) (Γ := Γ) (τ := .int) (c.temp "n")
      have ok : ∃ a, toNat (c.temp "n") term = .ok a := by
        unfold toNat
        split
        · split
          · exact ⟨_,rfl⟩
          · rw [temp]; exact ⟨_,rfl⟩
        · rw [temp]; exact ⟨_,rfl⟩
      obtain ⟨a,ok⟩ := ok
      exact ⟨a,by simp [natDest,nat,read,ok,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
    have no : natDest f.ty = .ok false := by
      generalize f.ty = ty at nat ⊢
      cases ty <;> first | rfl | exact (nat rfl).elim
    exact ⟨term,by simp [no,read,Bind.bind,Except.bind]; rfl⟩

private theorem shortCompatible {a m : St} {t info}
    (rows : RowChecks d fs a gs m) (same : a.body = b.body) (mem : (x,none) ∈ gs)
    (first : fs.find? (·.name == x.text) = some f)
    (seen : BodyBindings.visible b x.text = some (t,info)) : Check.compatible t f.ty = true := by
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨_,_,_,before,decl,check,_⟩ := rows.atField
  rw [first] at decl
  cases decl
  unfold BodyBindings.visible at seen
  rw [← (before.scope (fieldScopes d pre)).1.trans same] at seen
  cases check with
  | shorthand path accepted =>
    obtain ⟨ty,_⟩ := localPathRun (x := x) rfl seen path
    rwa [ty] at accepted

/-- Use the variable actually selected by the scope. A local named
self has priority over the receiver. Fallback requires the committed
local resolution at the field identifier. -/
theorem Visit.visibleShort {a m : St} {t info id σ}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (first : fs.find? (·.name == f.name) = some f)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (seen : BodyBindings.visible b f.name = some (t,info))
    (layout : c.lay f.ty = .ok σ) :
    ∃ v term, (c.locals.lookup f.name = some v ∨
      (c.locals.lookup f.name = none ∧ c.resAtRec c.unit x.span = some (.local_ f.name) ∧
        c.receiverFor f.name = some v)) ∧
      shortRead Φ Γ c x f σ v = .ok ⟨σ,term⟩ := by
  have test := List.find?_some found
  have name : x.text = f.name := eq_of_beq test
  have mem := List.mem_of_find?_eq_some found
  rw [← name] at first
  have hit := here.shortLocal selected scan route rows mem (t := t) (info := info)
    (by rw [name]; exact seen)
  have ok := shortCompatible rows route.before.2.1 mem first (t := t) (info := info)
    (by rw [name]; exact seen)
  obtain ⟨v,υ,which,lay,bound⟩ := here.frame.scope.visible _ _ _ seen
  rw [BodyExpr.compatibleLayout ok] at lay
  have eq : υ = σ := by rw [Cx.lay,lay] at layout; cases layout; rfl
  subst υ
  obtain ⟨term,read⟩ := scan.readVar (Φ := Φ) mem first hit layout bound
  refine ⟨v,term,?_,read⟩
  rcases which with shadow | ⟨miss,self,receiver⟩
  · exact .inl shadow
  exact .inr ⟨miss,by rw [name] at hit; exact hit,by simp [Cx.receiverFor,self,receiver]⟩

variable {a m : St} {id : Nat}

/-- Evidence before choosing the target environment. A computed spread
adds a temporary, but does not change the checker lookup or callee. -/
def ShortSource (b : St) (c : Cx) (x : Ident) (f : Check.Field) (σ : Ty) : Prop :=
  (∃ t info, BodyBindings.visible b f.name = some (t,info) ∧
    Check.compatible t f.ty = true ∧ c.resAtRec c.unit x.span = some (.local_ f.name)) ∨
  (∃ t i pts, c.locals.lookup f.name = none ∧ c.resAtRec c.unit x.span = some (.ctor t i) ∧
    σ = Front.sumTy pts ∧ c.payloadTys t = .ok pts ∧ pts[i]? = some .bool)

/-- Resolve every supplied shorthand using the actual path through
the surrounding fields. No spelling or destination is excluded. -/
theorem Visit.shortSource {σ}
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (scan : RecordScan depth k c fs gs base)
    (route : FieldRoute d b p args gs w id base fs a m mid)
    (rows : RowChecks d fs a gs m)
    (first : fs.find? (·.name == f.name) = some f)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (layout : c.lay f.ty = .ok σ) : ShortSource b c x f σ := by
  have test := List.find?_some found
  have name : x.text = f.name := eq_of_beq test
  have mem := List.mem_of_find?_eq_some found
  rw [← name] at first
  cases seen : BodyBindings.visible b f.name with
  | none =>
    have free := here.path.reflectsLocals selected here.clear _ seen
    obtain ⟨t,i,pts,hit,_,ty,types,index⟩ := here.shortConstructor selected scan route rows
      mem first layout (by rw [name]; exact seen)
    exact .inr ⟨t,i,pts,free,hit,ty,types,index⟩
  | some pair =>
    obtain ⟨t,info⟩ := pair
    have visible : BodyBindings.visible b x.text = some (t,info) := by rw [name]; exact seen
    have hit := here.shortLocal selected scan route rows mem visible
    rw [name] at hit
    exact .inl ⟨t,info,seen,shortCompatible rows route.before.2.1 mem first visible,hit⟩

theorem ShortSource.deeper (source : ShortSource b c x f τ) :
    ShortSource b c.deeper x f τ := by
  rcases source with localHit | ⟨t,i,pts,free,hit,eq,types,index⟩
  · exact .inl localHit
  exact .inr ⟨t,i,pts,free,hit,eq,types,index⟩

variable {ts : List Ty}

/-- A successful declaration traversal fixes the length of the zip.
Carry the original tuple index so an omitted field projects from
the right base component after any mix of earlier fields. -/
private theorem orderedRead
    {run : (Check.Field × Ty) × Nat → E (STm Φ Γ)}
    (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (step : ∀ i f σ, f ∈ fs → c.lay f.ty = .ok σ → ts[i]? = some σ →
      ∃ a, run ((f,σ),i) = .ok ⟨σ,a⟩) :
    ∃ xs, (fs.zip ts).zipIdx.mapM run = .ok xs ∧ xs.map (·.ty) = ts := by
  suffices ∀ (fields : List Check.Field) us j, fields.mapM (fun f : Check.Field => c.lay f.ty) = .ok us →
      (∀ f ∈ fields, f ∈ fs) → ts.drop j = us →
      ∃ xs, ((fields.zip us).zipIdx j).mapM run = .ok xs ∧ xs.map (·.ty) = us from
    this fs ts 0 mapped (fun _ h => h) rfl
  intro fields
  induction fields with
  | nil => intro us j eq _ _; cases eq; exact ⟨[],rfl,rfl⟩
  | cons f rest ih =>
    intro us j eq sub offset
    rw [List.mapM_cons] at eq
    cases lay : c.lay f.ty with
    | error => rw [lay] at eq; contradiction
    | ok σ =>
      rw [lay] at eq
      cases later : rest.mapM (c.lay ·.ty) with
      | error => rw [later] at eq; contradiction
      | ok tail =>
        rw [later] at eq
        change Except.ok (ε := String) (σ::tail) = .ok us at eq
        cases eq
        have index := congrArg (fun xs => xs[0]?) offset
        rw [List.getElem?_drop,Nat.add_zero] at index
        obtain ⟨a,hit⟩ := step j f σ (sub f (by simp)) lay index
        obtain ⟨xs,done,types⟩ := ih tail (j+1) later
          (fun y mem => sub y (List.mem_cons_of_mem _ mem)) (by
            rw [← List.drop_drop,offset]; rfl)
        exact ⟨⟨σ,a⟩ :: xs,by rw [List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,hit,done]; rfl,
          by simp [types]⟩

def ShortSources (b : St) (c : Cx) (fs : List Check.Field) (gs : Entries) : Prop :=
  ∀ {f : Check.Field} {x σ}, fs.find? (·.name == f.name) = some f →
    gs.find? (·.1.text == f.name) = some (x,none) → c.lay f.ty = .ok σ → ShortSource b c x f σ

private theorem declaredFirst (unique : (fs.map (·.name)).Nodup)
    (mem : f ∈ fs) : fs.find? (·.name == f.name) = some f := by
  induction fs with
  | nil => contradiction
  | cons g rest ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    have diff : g.name ≠ f.name := fun eq => fresh (List.mem_map.mpr ⟨f,later,eq.symm⟩)
    simp [diff,ih more later]

set_option maxHeartbeats 1600000 in
/-- Translate the actual declaration-ordered row. Explicit values use
the child induction, shorthand values read the current environment,
and omissions require an actual base at the declared tuple index. -/
theorem RecordScan.orderedRow {term : Option (Tm Φ Γ (Front.tupTy ts))}
    (scan : RecordScan depth k c fs gs base)
    (mapped : fs.mapM (c.lay ·.ty) = .ok ts)
    (scope : BodyEntry.Scope b Γ c)
    (rows : RowChecks d fs a gs m) (finish : RowFinish d id fs gs m base mid)
    (spread : term.isSome = base.isSome)
    (children : FieldValues d depth k Φ Γ c a m fs gs)
    (names : (fs.map (·.name)).Nodup)
    (shorts : ShortSources b c fs gs) :
    ∃ xs, trFields (k+1) Φ Γ c fs ts gs term = .ok xs ∧ xs.map (·.ty) = ts := by
  rw [trFields]
  apply orderedRead mapped
  intro i f σ mem layout index
  dsimp only
  cases found : gs.find? (·.1.text == f.name) with
  | none =>
    obtain ⟨_,_,eq,_⟩ := scan.inherited finish mem found
    cases term with
    | none => rw [eq] at spread; contradiction
    | some value => exact BodyExpr.fieldAt index value
  | some pair =>
    obtain ⟨x,_ | e⟩ := pair
    · have first := declaredFirst names mem
      have used := List.mem_of_find?_eq_some found
      rcases shorts first found layout with ⟨t,info,seen,ok,hit⟩ | ⟨t,j,pts,free,hit,rfl,types,slot⟩
      · obtain ⟨v,υ,which,lay,bound⟩ := scope.visible _ _ _ seen
        rw [BodyExpr.compatibleLayout ok] at lay
        have eq : υ = σ := by rw [Cx.lay,lay] at layout; cases layout; rfl
        subst υ
        have test := List.find?_some found
        have name : x.text = f.name := eq_of_beq test
        rw [← name] at first
        obtain ⟨value,read⟩ := scan.readVar (Φ := Φ) used first hit layout bound
        refine ⟨value,?_⟩
        rcases which with shadow | ⟨miss,self,receiver⟩
        · simp only [shadow]
          exact read
        have recv : c.receiverFor f.name = some v := by simp [Cx.receiverFor,self,receiver]
        have eq : (some (Check.Res.local_ f.name) == some (Check.Res.local_ f.name)) = true := by
          change (f.name == f.name) = true
          simp
        simp only [miss,hit,eq,↓reduceIte,recv]
        exact read
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (scan.shortRoom used _ _ hit))
      obtain ⟨value,read⟩ := constructorPath (Φ := Φ) (Γ := Γ) (k := l)
        (sp := x.span) (s := x.span) (by rw [Cx.res,hit]; rfl) types slot
      exact ⟨value,by simp [free,hit,read,Bind.bind,Except.bind,pure,Except.pure,Tm.at?,Tm.cast]⟩
    obtain ⟨pre,rest,u,v,g,sc,pos,earlier,decl,check,last,same,child,dest⟩ :=
      scan.written (f := f) rows found
    cases check with
    | explicit run =>
      obtain ⟨value,read⟩ := closeExplicit children (f := f) (g := g) (x := x) (e := e)
        ⟨mem,found,decl,⟨pre,rest,u,v,_,pos,earlier,run,last⟩,sc,same,child,dest⟩ layout
      exact ⟨value,by simp only [read]; rfl⟩

open BodyLimits (Scanned)
open BodyStmt (scanCx)

set_option maxHeartbeats 2000000 in
/-- The base translation chooses the environment in which the same
ordered row is checked. Only a computed base binds a fresh variable. -/
theorem Visit.orderedRecord
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1))
    (ty : raw.ty = .def_ id) (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs m)
    (finish : RowFinish d id fs gs m base mid) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ := by
  obtain ⟨_,ts,rfl,layout,_⟩ := here.structLayout selected plain ty decl rows finish
  obtain ⟨k,rfl,pass⟩ := structBudget layout scan
  have names := (here.publications.record layout.decl).names
  have route : FieldRoute d b p args gs w id base fs a m mid := .record start decl finish
  have shorts : ShortSources b c fs gs :=
    fun first found lay => here.shortSource selected pass route rows first found lay
  have supplied := here.indexedFields selected plain fits scan smaller ty start decl rows finish
  apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
  have ordinary := closeWritten (depth := depth-1) (Φ := Φ) here plain fits smaller ty route
  cases finish with
  | whole full =>
    obtain ⟨xs,run,types⟩ := pass.orderedRow (id := id) (term := none)
      layout.types here.frame.scope rows (.whole full) rfl (ordinary supplied) names shorts
    refine ⟨Tm.tup ts xs types,?_⟩
    rw [tr,plain]
    simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,run,
      tupOf,dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
    rfl
  | update check =>
    have passed := pass.2 _ rfl
    obtain ⟨term,run⟩ := spreadTerm here selected plain fits smaller ty start decl rows check passed
    obtain ⟨simple,computed⟩ := supplied check passed run
    by_cases variableBase : ∃ v, term.e = .var v
    · obtain ⟨xs,fields,types⟩ := pass.orderedRow (term := some term) layout.types
        here.frame.scope rows (.update check) rfl (ordinary (simple variableBase)) names shorts
      obtain ⟨v,eq⟩ := variableBase
      refine ⟨Tm.tup ts xs types,?_⟩
      rw [tr,plain]
      simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,run,eq,
        fields,tupOf,dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
      rfl
    have nonvar : ∀ v, term.e ≠ .var v := fun v eq => variableBase ⟨v,eq⟩
    obtain ⟨bv,bound⟩ := freshRead (Φ := Φ) (Γ := Γ) (τ := Front.tupTy ts) (c.temp "base")
    have deeper : RecordScan (depth-1) k c.deeper fs gs _ := pass
    have children : FieldValues d (depth-1) k Φ (Γ.extend (c.temp "base") (Front.tupTy ts))
        c.deeper a m fs gs := closeComputed here plain fits smaller ty start decl rows check
      layout.lay run nonvar (computed nonvar)
    obtain ⟨xs,fields,types⟩ := deeper.orderedRow (term := some bv) layout.types
      (here.baseFrame _).scope rows (.update check) rfl children names
      (fun first found lay => (shorts first found lay).deeper)
    refine ⟨Tm.letIn (c.temp "base") term (Tm.tup ts xs types),?_⟩
    rw [tr,plain]
    simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,run,bound,
      fields,tupOf,dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
    rfl

set_option maxHeartbeats 1600000 in
/-- A named payload uses the tag selected by the checker, even if
another constructor has fields with the same names. The declaration
index determines both the row and the final sum injection. -/
theorem Visit.orderedVariant {u i cs}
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
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid)) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs none) s) τ := by
  obtain ⟨read,lookup⟩ := here.namedRead selected scan ty start ctor ctors rows note
  have atIndex : ∃ owner decl item, c.st.types[id]? = some ⟨owner,.variant decl⟩ ∧
      decl[i]? = some item ∧ item.fields = (cs.getD [])[i]!.fields := by
    rw [read] at lookup
    cases decl : c.st.types[id]? with
    | none => simp [Cx.literalCtor,Cx.ctorInfo,decl] at lookup
    | some item =>
      obtain ⟨name,kind⟩ := item
      cases kind <;> simp [Cx.literalCtor,Cx.ctorInfo,decl,guard,pure,Except.pure] at lookup
      rename_i constructors
      cases hit : constructors[i]? with
      | none => simp [hit] at lookup
      | some value =>
        refine ⟨name,constructors,value,rfl,hit,?_⟩
        simpa [List.getElem?_map,hit] using lookup
  obtain ⟨_,decl,item,table,index,same⟩ := atIndex
  have names := here.publications.variant table _ (List.mem_of_getElem? index)
  have tag : (BodyStmt.Guard.rows decl)[i]? = some (item.name,item.fields) := by
    rw [BodyStmt.Guard.rows,List.getElem?_map,index]; rfl
  rw [same] at names tag
  have clear : c.st.opaqueTys = [] := by
    obtain ⟨_,_,hc⟩ := here.checked
    obtain ⟨history⟩ := BodyHistory.checkedHistory hc
    rw [here.finalState]
    exact BodyHistory.Pass.noOpaque history
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some τ := by
    rw [here.finalState,← ty]; exact here.rawLayout
  have info : c.ctorInfo (.def_ id) = .ok (BodyStmt.Guard.rows decl) := by
    rw [Cx.ctorInfo,table]; rfl
  obtain ⟨pts,rfl,types,all⟩ := flatLayouts clear info layout
  obtain ⟨ts,fields,slot,_⟩ := all _ i (List.mk_mem_zipIdx_iff_getElem?.mpr tag)
  change (cs.getD [])[i]!.fields.mapM (c.lay ·.ty) = .ok ts at fields
  have recorded : c.checkTy s = .ok (.def_ id) := here.readDef selected trivial ty
  obtain ⟨k,rfl,pass⟩ := namedBudget plain recorded lookup scan
  have route : FieldRoute d b p args gs w id none (cs.getD [])[i]!.fields u m mid :=
    .named start ctor ctors complete note
  have children : FieldValues d (depth-1) k Φ Γ c u m (cs.getD [])[i]!.fields gs :=
    closeWritten here plain fits smaller ty route
      (here.indexedOther (depth := depth-1) selected plain fits smaller ty route names)
  obtain ⟨xs,run,ordered⟩ := pass.orderedRow (id := id)
    (term := (none : Option (Tm Φ Γ (Front.tupTy ts)))) fields here.frame.scope rows
    (.whole complete) rfl children names
    (fun first found lay => here.shortSource selected pass route rows first found lay)
  obtain ⟨value,payload⟩ := rowPayload ordered
  obtain ⟨term,hit⟩ := injectAt slot value
  have lay : c.lay (.def_ id) = .ok (Front.sumTy pts) := by rw [Cx.lay,layout]; rfl
  apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
  refine ⟨term,?_⟩
  rw [tr,plain]
  simp only [recorded,lay,table,lookup,fields,types,run,payload,hit,
    Bind.bind,Except.bind,pure,Except.pure,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Tm.at?,dite_eq_left rfl,Tm.cast] <;> rfl

/-- Dispatch from the successful checker run. A named constructor is
selected only after ruling out the option case by the local scan. -/
theorem Visit.orderedStruct
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.struct p args gs base) s)))
    (smaller : ∀ {Δ cx}, SmallerValues rs Φ Δ cx (d+1)) :
    BodyExpr.Ready n Φ Γ c (.mk (.struct p args gs base) s) τ := by
  have run := here.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  obtain ⟨construction,_⟩ := structChecks run
  cases construction with
  | record start decl rows finish =>
    exact here.orderedRecord selected plain fits scan smaller rfl start decl rows finish
  | variant start ctor ctors rows complete note =>
    have payload := here.namedPayload selected start ctor ctors rows note
    obtain ⟨id,rfl⟩ := here.namedOwner selected scan rfl payload
    exact here.orderedVariant selected plain fits scan smaller rfl start ctor ctors rows complete note

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
