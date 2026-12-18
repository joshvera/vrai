import Pipeline.Surface.Tr.Whole.Records.BodyRecordInduction
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNameSite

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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
