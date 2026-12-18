import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. Declaration-order rows with local and constructor
shorthands. Only an omitted field needs the spread projection. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open Families.Records (Entries Row Slot)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {b : Check.St}
  {gs : Entries} {ts : List Ty} {fs : List Check.Field} {k : Nat}
  {base : Option (Tm Φ Γ (Front.tupTy ts))}

/-- Look up the shorthand in the actual checker scope. A receiver and
a conversion to Nat require separate translator branches. -/
inductive Short (b : Check.St) (c : Cx) (x : Ident) (f : Check.Field) : Ty → Prop where
  | localName {t o τ}
      (visible : (b.body.scopes.findSome? fun sc => sc.lookup f.name) = some (t,o))
      (ordinary : f.name ≠ "self") (accepted : Check.compatible t f.ty = true)
      (layout : Front.lay c.st Front.layDepth f.ty = some τ)
      (simple : natNested f.ty = false) (plain : natDest f.ty = .ok false) : Short b c x f τ
  | constructorName {t i pts}
      (free : c.locals.lookup f.name = none)
      (res : c.resAtRec c.unit x.span = some (.ctor t i))
      (types : c.payloadTys t = .ok pts) (index : pts[i]? = some .bool) :
      Short b c x f (Front.sumTy pts)

/-- A local shorthand reads a variable directly. Only a constructor
needs fuel for the call to trPath. -/
def ShortRoom (c : Cx) (k : Nat) (x : Ident) : Prop :=
  ∀ t i, c.resAtRec c.unit x.span = some (.ctor t i) → 0 < k

theorem RecordScan.shortRoom {depth : Nat} {source} {x : Ident}
    (scan : RecordScan depth k c fs gs source) (mem : (x,none) ∈ gs) :
    ShortRoom c k x := by
  intro t i hit
  obtain ⟨⟨sc,same,_,all⟩,_⟩ := scan
  have pass := all _ mem
  have ctor : BodyLimits.resolved sc x.span = some (.ctor t i) := by
    rw [BodyLimits.resolved,same]; exact hit
  apply Nat.pos_of_ne_zero
  intro zero
  cases found : fs.find? (·.name == x.text) with
  | none => exact BodyLayout.RecordVisit.RowIssue.rejects (.absent found) pass
  | some f =>
    exact BodyLayout.RecordVisit.RowIssue.rejects
      (.shorthand found (.constructor ctor (by omega))) pass

/-- Constants and atoms have named limits. An admitted shorthand
has a conflict-free local or constructor resolution at its own span. -/
theorem RecordScan.shortResolution {depth : Nat} {source} {x : Ident}
    (scan : RecordScan depth k c fs gs source) (mem : (x,none) ∈ gs) :
    BodyLimits.Failure.resolutionClash (ValueScan.scanCx c) x.span = false ∧
    ((∃ name, c.resAtRec c.unit x.span = some (.local_ name)) ∨
      ∃ t i, c.resAtRec c.unit x.span = some (.ctor t i) ∧ 0 < k) := by
  obtain ⟨sc,same,_,all⟩ := scan.1
  have pass := all _ mem
  cases found : fs.find? (·.name == x.text) with
  | none => exact (BodyLayout.RecordVisit.RowIssue.rejects (.absent found) pass).elim
  | some f =>
    have excludes : ∀ {kind}, BodyLayout.RecordVisit.ShortIssue sc (k+1) x f.ty kind → False :=
      fun why => BodyLayout.RecordVisit.RowIssue.rejects (.shorthand found why) pass
    have clean : BodyLimits.Failure.resolutionClash sc x.span = false :=
      Bool.eq_false_iff.mpr fun clash => excludes (.conflict clash)
    refine ⟨by rw [← same]; exact clean,?_⟩
    cases hit : BodyLimits.resolved sc x.span with
    | none => exact (excludes (.unresolved clean hit)).elim
    | some res =>
      have read : c.resAtRec c.unit x.span = some res := by
        rw [BodyLimits.resolved,same] at hit
        exact hit
      cases res with
      | local_ => exact .inl ⟨_,read⟩
      | ctor => exact .inr ⟨_,_,read,scan.shortRoom mem _ _ read⟩
      | const => exact (excludes (.constant hit)).elim
      | atom => exact (excludes (.atom hit)).elim
      | fn => exact (excludes (.function clean hit)).elim

theorem Short.slot {x : Ident} {f : Check.Field} {τ : Ty} {j : Nat}
    (scope : BodyEntry.Scope b Γ c) (found : gs.find? (·.1.text == f.name) = some (x,none))
    (h : Short b c x f τ) (room : ShortRoom c k x) :
    ∃ a, Slot k c gs base f τ j a := by
  cases h with
  | localName visible ordinary accepted layout simple plain =>
    obtain ⟨v,σ,localVar,lay,bound⟩ := scope.visible _ _ _ visible
    rw [BodyExpr.compatibleLayout accepted,layout] at lay
    cases lay
    rcases localVar with localVar | ⟨_,self,_⟩
    · obtain ⟨a,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) bound
      exact ⟨a,.localName found localVar simple plain read⟩
    exact False.elim (ordinary self)
  | constructorName free res types index =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (room _ _ res))
    obtain ⟨a,hit⟩ := constructorPath (Φ := Φ) (Γ := Γ) (k := k) (sp := x.span)
      (s := x.span) (by rw [Cx.res,res]; rfl) types index
    exact ⟨a,.constructorName found free res hit (by simp [Tm.at?,Tm.cast,pure,Except.pure])⟩

def Supplied (Φ : FnTyEnv) (Γ : TyEnv) (b : Check.St) (c : Cx) (gs : Entries)
    (k : Nat) (spread : Bool) (f : Check.Field) (τ : Ty) : Prop :=
  match gs.find? (·.1.text == f.name) with
  | some (_,some e) => ∃ a, trDest k Φ Γ c f.ty τ e = .ok a
  | some (x,none) => Short b c x f τ ∧ ShortRoom c k x
  | none => spread = true

/-- The two lists must have the same length. Index by the declaration,
so source order, repeated expressions and equal field types are harmless. -/
theorem suppliedRow (scope : BodyEntry.Scope b Γ c)
    (length : fs.length = ts.length)
    (children : ∀ (i : Nat) f τ, fs[i]? = some f → ts[i]? = some τ →
      Supplied Φ Γ b c gs k base.isSome f τ) :
    ∃ xs, Row k c gs base 0 fs ts xs := by
  have go : ∀ (fields : List Check.Field) (types : List Ty) (j : Nat),
      fields.length = types.length →
      (∀ (i : Nat) f τ, fields[i]? = some f → types[i]? = some τ →
        ts[j+i]? = some τ ∧ Supplied Φ Γ b c gs k base.isSome f τ) →
      ∃ xs, Row k c gs base j fields types xs := by
    intro fields
    induction fields with
    | nil =>
      intro types j h _
      cases types with
      | nil => exact ⟨[],.nil⟩
      | cons => simp at h
    | cons f rest ih =>
      intro types j h kids
      cases types with
      | nil => simp at h
      | cons τ tail =>
        obtain ⟨xs,row⟩ := ih tail (j+1) (Nat.succ.inj h) (by
          intro i g σ field ty
          rw [show j+1+i = j+(i+1) by omega]
          exact kids (i+1) g σ field ty)
        obtain ⟨index,child⟩ := kids 0 f τ rfl rfl
        unfold Supplied at child
        cases found : gs.find? (·.1.text == f.name) with
        | none =>
          rw [found] at child
          cases base with
          | none => contradiction
          | some val =>
            obtain ⟨_,read⟩ := BodyExpr.fieldAt index val
            exact ⟨_,.cons (.inherited found rfl read) row⟩
        | some pair =>
          obtain ⟨x,_ | e⟩ := pair
          · rw [found] at child
            obtain ⟨_,slot⟩ := Short.slot (base := base) (j := j) (k := k) scope found child.1 child.2
            exact ⟨_,.cons slot row⟩
          · rw [found] at child
            obtain ⟨_,hit⟩ := child
            exact ⟨_,.cons (.explicit found hit) row⟩
  exact go fs ts 0 length (fun i f τ h t => ⟨by simpa using t,children i f τ h t⟩)

variable {a m : Check.St} {d : Nat} {x : Ident} {f : Check.Field} {τ : Ty}

/-- A direct local shorthand reads the checker spelling. Receiver
fallback and Nat conversion are different translator branches. -/
def LocalShort (b : Check.St) (f : Check.Field) : Prop :=
  (∃ t info, (b.body.scopes.findSome? fun sc => sc.lookup f.name) = some (t,info)) ∧
  f.name ≠ "self" ∧ natNested f.ty = false ∧ natDest f.ty = .ok false

/-- A shorthand has a path check at its own identifier span. Recover
the local's type from that path before using the compatibility check. -/
theorem FieldCheck.localShort
    (check : FieldCheck d a x f.ty none m)
    (same : a.body = b.body) (name : x.text = f.name)
    (layout : c.lay f.ty = .ok τ) (direct : LocalShort b f) :
    Short b c x f τ := by
  obtain ⟨⟨t,info,seen⟩,ordinary,simple,plain⟩ := direct
  have visible : (a.body.scopes.findSome? fun sc => sc.lookup x.text) = some (t,info) := by
    rw [same,name]; exact seen
  cases check with
  | shorthand path accepted =>
    obtain ⟨ty,_⟩ := localPathRun (x := x) rfl visible path
    rw [ty] at accepted
    refine .localName seen ordinary accepted ?_ simple plain
    rw [Cx.lay] at layout
    split at layout <;> cases layout
    assumption

/-- Earlier supplied values may have changed the checker recording.
Lookup uses the scope at the actual shorthand transition. -/
theorem RowChecks.localShort (rows : RowChecks d fs a gs m) (same : a.body = b.body)
    (values : FieldScopes d gs)
    (first : fs.find? (·.name == f.name) = some f)
    (found : gs.find? (·.1.text == f.name) = some (x,none))
    (layout : c.lay f.ty = .ok τ) (direct : LocalShort b f) :
    Short b c x f τ := by
  have key := List.find?_some found
  have name : x.text = f.name := eq_of_beq key
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp (List.mem_of_find?_eq_some found)
  obtain ⟨u,g,v,before,decl,check,_⟩ := rows.atField
  rw [name,first] at decl
  cases decl
  have body := (before.scope (fun mem => values (List.mem_append_left _ mem))).1
  exact check.localShort (body.trans same) name layout direct

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
