import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan

/-! F0019, #440. Translate explicit fields in declaration order using
the checks and budgets at their written positions. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned AtTypeScan ScanCx)
open BodyLimits.Failure (visit immediate destination)
open BodyStmt (scanCx)
open Families.Records (Entries Layout)

variable {st a b m mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {d fuel id n depth k : Nat} {p : _root_.Surface.Path} {args : List TypeExpr} {s : Span}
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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
