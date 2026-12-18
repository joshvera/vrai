import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodyRecordPublication
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingNodes
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingConstants
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPatterns
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingDomains
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutBounds

/-! F0019, #440. Apply the expression and record cases at the checker
depth of each occurrence. The remaining laws are proof obligations.
They do not change selection, the scan or the source grammar. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (RequestRoots)

variable {st b u z : St} {rs : RequestRoots st} {i n : Nat} {Γ : TyEnv} {c : Cx}
  {Φ : FnTyEnv} {e : SExpr} {s : Span} {w : Option Check.Ty} {r v : V} {τ : Ty}

/-- expectedV may change a source type. Its layout still agrees with
the intrinsic type at the same occurrence. -/
theorem Trace.intrinsicLayout (h : Trace i b e w r u v z) :
    Front.lay st Front.layDepth r.ty = Front.lay st Front.layDepth v.ty := by
  cases w with
  | none => rw [h.resultEq]
  | some t => exact (compatibleLayout (h.accepts t rfl)).trans h.expectedLayout.symm

/-- A lookup at the path span has to explain the actual lexical source
or the declared constructor slot. Constants need a separate body check. -/
def PathInfo (b : St) (c : Cx) (p : _root_.Surface.Path) (raw : Check.Ty) (τ : Ty) : Prop :=
  match c.resAtRec c.unit p.span with
  | some (.local_ x) =>
    ∃ o, (b.body.scopes.findSome? fun sc => sc.lookup x) = some (raw,o)
  | some (.ctor t j) =>
    ∃ ts, c.payloadTys t = .ok ts ∧ ts[j]? = some .bool ∧ τ = Front.sumTy ts
  | some (.atom ..) => τ = .atom
  | some (.const _) => True
  | _ => False

/-- Check the expression supplied for each field. An omission is legal
only with a spread. Shorthand belongs to a different case. -/
def FieldChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (fs : List Check.Field) (gs : Families.Records.Entries) (spread : Bool) : Prop :=
  ∀ f ∈ fs, ∀ t, c.lay f.ty = .ok t →
    match gs.find? (·.1.text == f.name) with
    | some (_,some e) => ∃ a, trDest k Φ Γ c f.ty t e = .ok a
    | some (_,none) => False
    | none => spread = true

/-- The declaration determines the order and the layout of every
inherited slot. Even a computed spread needs no field-read hypothesis. -/
theorem orderedFields {ts us : List Ty} {fs : List Check.Field} {gs : Families.Records.Entries}
    {base : Option (Tm Φ Γ (Front.tupTy ts))} {j : Nat}
    (decl : fs.mapM (c.lay ·.ty) = .ok us) (offset : ts.drop j = us)
    (kids : FieldChildren Φ Γ c n fs gs base.isSome) :
    ∃ xs, Families.Records.Row n c gs base j fs us xs := by
  induction fs generalizing j us with
  | nil => cases decl; exact ⟨[],.nil⟩
  | cons f fs ih =>
    rw [List.mapM_cons] at decl
    cases lay : c.lay f.ty with
    | error => rw [lay] at decl; contradiction
    | ok t =>
      rw [lay] at decl
      cases rest : fs.mapM (c.lay ·.ty) with
      | error => rw [rest] at decl; contradiction
      | ok tail =>
        rw [rest] at decl
        change Except.ok (ε := String) (t::tail) = .ok us at decl
        cases decl
        have slot : ts[j]? = some t := by
          have h := congrArg (fun xs => xs[0]?) offset
          change (ts.drop j)[0]? = some t at h
          rw [List.getElem?_drop] at h
          exact h
        have after : ts.drop (j+1) = tail := by
          rw [← List.drop_drop,offset]; rfl
        obtain ⟨xs,row⟩ := ih rest after (fun g hg => kids g (List.mem_cons_of_mem _ hg))
        have term := kids f (by simp) _ lay
        cases found : gs.find? (·.1.text == f.name) with
        | some pair =>
          rw [found] at term
          obtain ⟨x,_ | e⟩ := pair
          · contradiction
          · obtain ⟨a,child⟩ := term
            exact ⟨_,.cons (.explicit found child) row⟩
        | none =>
          rw [found] at term
          cases base with
          | none => contradiction
          | some b =>
            obtain ⟨_,read⟩ := fieldAt slot b
            exact ⟨_,.cons (.inherited found rfl read) row⟩

/-- A computed spread puts the explicit field expressions under its
own binder. A variable base leaves the environment unchanged. -/
def RowChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (fs : List Check.Field) (ts : List Ty) (gs : Families.Records.Entries) :
    Option SExpr → Prop
  | none => FieldChildren Φ Γ c k fs gs false
  | some x => ∃ a, trAt (k+1) Φ Γ c (Front.tupTy ts) x = .ok a ∧
    ((∃ name, a.e = .var name) → FieldChildren Φ Γ c k fs gs true) ∧
    ((∀ name, a.e ≠ .var name) →
      FieldChildren Φ (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper k fs gs true)

/-- A supplied initializer needs the type chosen by the declaration
lookup and its checked argument. trDest is assembled below. -/
def FieldValues (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (fs : List Check.Field) (gs : Families.Records.Entries) (spread : Bool) : Prop :=
  ∀ f ∈ fs, ∀ t, c.lay f.ty = .ok t →
    match gs.find? (·.1.text == f.name) with
    | some (x,some e) => fs.find? (·.name == x.text) = some f ∧
      (mentionsNat f.ty = true → RecordedLayout c e.sp t) ∧
      ∃ a, trAt (k-1) Φ Γ c t e = .ok a
    | some (_,none) => True
    | none => spread = true

theorem FieldValues.terms {k d fs gs base spread source}
    (values : FieldValues Φ Γ c k fs gs spread)
    (reads : ExplicitReads d source (k+2) fs gs base)
    (full : ∀ x, (x,none) ∉ gs)
    (same : ∀ e t, NatStep source e t → NatStep c e t) :
    FieldChildren Φ Γ c k fs gs spread := by
  intro f mem t lay
  have input := values f mem t lay
  cases found : gs.find? (·.1.text == f.name) with
  | none => rw [found] at input; exact input
  | some pair =>
    have listed := List.mem_of_find?_eq_some found
    rw [found] at input
    obtain ⟨x,_ | e⟩ := pair
    · exact False.elim (full x listed)
    obtain ⟨hit,record,a,term⟩ := input
    obtain ⟨g,lookup,step,scan⟩ := reads.1 x e listed
    cases hit.symm.trans lookup
    have room := ScanTrace.atTypeRoom scan
    obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
    rw [show m+2-1 = m+1 from rfl] at term
    by_cases nat : mentionsNat f.ty = true
    · have layout : Front.lay c.st Front.layDepth f.ty = some t := by
        unfold Cx.lay at lay
        split at lay <;> try contradiction
        cases lay; assumption
      exact (same e f.ty step).term nat (record nat) layout term
    have scalar : ¬ (f.ty == .nat) = true := fun eq => nat (by rw [eq_of_beq eq]; rfl)
    change ∃ a, trDest (m+2) Φ Γ c f.ty t e = .ok a
    rw [trDest.eq_def]
    by_cases met : (c.wantAtRec c.unit e.sp).isSome = true
    · simp only [met,↓reduceIte,term]; exact ⟨_,rfl⟩
    simp only [met,↓reduceIte,natNested,Bool.eq_false_iff.mpr nat,Bool.and_false,
      Bool.false_eq_true,natDest,Bool.eq_false_iff.mpr scalar,Bind.bind,Except.bind,
      pure,Except.pure,Bool.not_false,term]
    exact ⟨_,rfl⟩

def RowValues (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (k : Nat)
    (fs : List Check.Field) (ts : List Ty) (gs : Families.Records.Entries) :
    Option SExpr → Prop
  | none => FieldValues Φ Γ c k fs gs false
  | some x => ∀ a, trAt (k+1) Φ Γ c (Front.tupTy ts) x = .ok a →
    ((∃ name, a.e = .var name) → FieldValues Φ Γ c k fs gs true) ∧
    ((∀ name, a.e ≠ .var name) →
      FieldValues Φ (Γ.extend (c.temp "base") (Front.tupTy ts)) c.deeper k fs gs true)

theorem RowValues.children {k d fs ts gs base}
    (values : RowValues Φ Γ c k fs ts gs base)
    (reads : ExplicitReads d c (k+2) fs gs base) (full : ∀ x, (x,none) ∉ gs)
    (spread : ∀ x, base = some x → ∃ a, trAt (k+1) Φ Γ c (Front.tupTy ts) x = .ok a) :
    RowChildren Φ Γ c k fs ts gs base := by
  cases base with
  | none => exact FieldValues.terms values reads full (fun _ _ step => step)
  | some x =>
    obtain ⟨a,term⟩ := spread x rfl
    obtain ⟨direct,computed⟩ := values a term
    exact ⟨a,term,fun var => (direct var).terms reads full (fun _ _ step => step),
      fun bound => (computed bound).terms reads full (fun _ _ step => step)⟩

theorem rowTerm {id name fs ts gs base}
    (layout : Families.Records.Layout c s id name fs ts)
    (row : RowChildren Φ Γ c n fs ts gs base) (p : _root_.Surface.Path) (args : List TypeExpr) :
    ∃ a, tr (n+2) Φ Γ c (.mk (.struct p args gs base) s) = .ok ⟨Front.tupTy ts,a⟩ := by
  cases base with
  | none =>
    obtain ⟨_,written⟩ := orderedFields (base := (none : Option (Tm Φ Γ (Front.tupTy ts))))
      (j := 0) layout.types rfl row
    exact ⟨_,Families.Records.construct layout written p args⟩
  | some x =>
    obtain ⟨a,child,simple,computed⟩ := row
    by_cases h : ∃ name, a.e = .var name
    · obtain ⟨_,written⟩ := orderedFields (base := some a) (j := 0) layout.types rfl (simple h)
      obtain ⟨_,name⟩ := h
      exact ⟨_,Families.Records.update layout child name written p args⟩
    · have nonvar : ∀ name, a.e ≠ .var name := fun name eq => h ⟨name,eq⟩
      obtain ⟨b,bound⟩ := BodyRecords.freshRead (Φ := Φ) (Γ := Γ) (τ := Front.tupTy ts) (c.temp "base")
      obtain ⟨_,written⟩ := orderedFields (base := some b) (c := c.deeper) (j := 0)
        layout.types rfl (computed nonvar)
      exact ⟨_,Families.Records.computed layout child nonvar bound written p args⟩

/-- A checked guarded match is a value expression. The checker rejects
the action context before it visits the scrutinee. The coverage test uses
only unguarded arms, so this is distinct from an ordinary match. -/
theorem guardedMatchRun {x arms}
    (run : (Check.exprBodyAt (i+1) (.mk (.guardedMatch x arms) s) w).run b = .ok (r,u)) :
    b.body.ctx ≠ .action ∧ ∃ v a, (Check.exprAt i x none).run b = .ok (v,a) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · contradiction
  · rename_i value
    refine ⟨fun h => value (by rw [h]; rfl),?_⟩
    obtain ⟨v,a,child,_⟩ := BodyHistory.bindRun run
    exact ⟨v,a,child⟩

/-- Remaining direct expression cases. A changed expectation is handled
separately, so an ordinary projection or arithmetic operation cannot use
this premise. This is an index of open proofs, never a scanner decision. -/
def Pending (c : Cx) (raw : Check.Ty) : ExprKind → Prop
  | .path p => ∃ key, c.resAtRec c.unit p.span = some (.const key)
  | .genericPath _ _ (some _) => True
  | .field _ f => c.resAtRec c.unit f.span ≠ none
  | .struct _ _ gs _ =>
    (∃ id name cs, raw = .def_ id ∧ c.st.types[id]? = some ⟨name,.variant cs⟩) ∨
    ∃ f, (f,none) ∈ gs
  | .setOf _ bs _ => bs ≠ []
  | .seqOf _ (b :: _) _ => SeqHead c b
  | .mapOf key _ bs => bs ≠ [] ∧ BodyLimits.keyMatches key bs = true
  | .call .. | .method .. | .quant .. => True
  | .block (.mk ss _ _) => ¬ NamedLets c ss
  | _ => False

/-- Only singleton tuples can preserve a scalar bit-vector layout
while the Nat predicate descends into a component. -/
theorem bitLayoutNoNat {st : Check.St} {n : Nat} {t : Check.Ty} {s w}
    (layout : Front.lay st n t = some (.bv s w)) (nat : mentionsNat t = true) : False := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases n with
    | zero => rw [Front.lay] at layout; contradiction
    | succ n =>
      cases t <;> rw [mentionsNat] at nat <;> try contradiction
      all_goals rw [Front.lay] at layout
      all_goals simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
        reduceCtorEq,and_false,exists_false] at layout
      all_goals try contradiction
      rename_i xs
      obtain ⟨ts,items,shape⟩ := layout
      match ts with
      | [] | _::_::_ => contradiction
      | [t] =>
        cases shape
        cases n with
        | zero => rw [Front.layAll] at items; contradiction
        | succ n =>
          cases xs with
          | nil => rw [mentionsNatAny] at nat; contradiction
          | cons x xs =>
            rw [Front.layAll] at items
            simp only [Option.bind_eq_some_iff,Bind.bind,pure,Option.some.injEq,
              List.cons.injEq] at items
            obtain ⟨_,elem,_,tail,rfl,rfl⟩ := items
            cases xs with
            | nil =>
              simp only [mentionsNatAny,Bool.or_false] at nat
              exact ih n (by omega) elem nat
            | cons _ _ =>
              cases n <;> rw [Front.layAll] at tail <;>
                simp [Bind.bind,pure,Option.bind_eq_some_iff] at tail

theorem LayoutRecording.argument (history : LayoutRecording rs c)
    (path : ValuePath rs c i b e w n) (state : c.st = st)
    (run : (Check.exprAt i e w).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    RecordedLayout c e.sp τ := by
  obtain ⟨j,r,m,rfl,trace⟩ := traceExpr run
  obtain ⟨_,inner,_⟩ := trace.continuation
  obtain ⟨t,hit,same⟩ := history path inner
  unfold RecordedLayout
  rw [hit,state]
  change Front.lay st Front.layDepth t = some τ
  exact same.trans (trace.intrinsicLayout.trans layout)

/-- The field-building loop in fields and in the generic instantiation
branch. The latter uses the remaining type-checker depth. -/
def buildFields (d : Nat) (ds : List FieldDecl) (init : List Check.Field) :
    Check.M (List Check.Field) := do
  let mut out := init
  for x in ds do
    if out.any (·.name == x.name.text) then Check.err x.name.span s!"field {x.name.text} is declared twice"
    out := out ++ [⟨x.name.text, ← Check.tyAt d x.ty⟩]
  return out

def FieldsBuilt (fs : List Check.Field) : Prop :=
  ∃ d ds a z, (buildFields d ds []).run a = .ok (fs,z)

theorem FieldsBuilt.concrete {ds a fs z} (run : (Check.fields ds).run a = .ok (fs,z)) :
    FieldsBuilt fs :=
  ⟨checkDepth,ds,a,z,run⟩

section
open BodyHistory (bindRun bindResult)
open BodyHistory.Pass (uncatch inUnitEffect listMap)

private theorem declarationFields {i sub d ds fs}
    (run : (Check.inDeclaration i sub (buildFields d ds [])).run b = .ok (fs,z)) :
    FieldsBuilt fs := by
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,good,last⟩ := bindResult run
  cases last
  obtain ⟨_,inside,rfl⟩ := inUnitEffect (uncatch good (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at inside
  obtain ⟨⟨_,_⟩,step,endRun⟩ := bindResult inside
  cases endRun
  have h := uncatch step (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,bodyRun,endBody⟩ := bindResult h
  cases endBody
  have wrapped := uncatch bodyRun (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at wrapped
  obtain ⟨⟨_,_⟩,loop,last⟩ := bindResult wrapped
  cases last
  have ok := uncatch loop (fun _ => ⟨_,rfl⟩)
  exact ⟨d,ds,_,_,ok⟩

/-- Reuse the publication invariant for both declaration passes.
Even a reserved row has the empty field-building run. -/
theorem FieldsBuilt.published (initial : St) {id fs} (pub : BodyRecords.FieldPublication id fs) :
    FieldsBuilt fs := by
  cases pub with
  | reserved empty =>
    subst fs
    exact ⟨0,[],initial,initial,rfl⟩
  | ordinary checked _ => exact FieldsBuilt.concrete checked
  | @specialized a m _ unit sub d decls checked _ =>
    exact declarationFields (b := a) (z := m) (i := unit) (sub := sub)
      (d := d) (ds := decls) checked

private theorem fieldsSafe (d i sub ds) :
    BodyHistory.Pass.Safe (Check.inDeclaration i sub (buildFields d ds [])) := by
  have _ih := BodyHistory.Pass.step d
  unfold buildFields
  intro lock r
  checker_effect

/-- On a miss, the checker reserves a row before elaborating the fields.
Nested instantiations may grow the table but preserve that reservation. -/
theorem FieldsBuilt.specialized {d key tys sp t item unit}
    (miss : b.monoTypes.lookup (key,tys) = none)
    (entry : b.genericStructs.get? key = some (item,unit))
    (run : (Check.instTysAt (d+1) key tys sp).run b = .ok (t,z)) :
    ∃ id name fs, t = .def_ id ∧ z.types[id]? = some ⟨name,.struct fs⟩ ∧ FieldsBuilt fs := by
  rw [Check.instTysAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,read,rest⟩ := bindRun run
  clear run
  cases read
  rw [miss] at rest
  dsimp only at rest
  obtain ⟨shown,a,showRun,after⟩ := bindRun rest
  have safe : BodyHistory.Pass.Safe (tys.mapM Check.showTy) :=
    fun _ _ => listMap fun x _ => BodyHistory.Pass.Safe.showTy x _ _
  have same := ((safe.run showRun).names rfl).2
  obtain ⟨_,_,again,branch⟩ := bindRun after
  clear after rest
  cases again
  rw [same,entry] at branch
  dsimp only at branch
  obtain ⟨id,m,first,rest⟩ := bindRun branch
  clear branch
  obtain ⟨fs,w,body,last⟩ := bindRun rest
  clear rest
  let sub := (item.typeParams.map (·.text)).zip tys
  have fieldRun : (Check.inDeclaration unit sub
      (buildFields d item.fields [])).run m = .ok (fs,w) := by
    unfold buildFields
    dsimp only [sub]
    exact body
  clear body
  have keep := (fieldsSafe d unit sub item.fields).tables (s := m) (a := fs) (t := w) fieldRun
  have built := declarationFields (b := m) (z := w) (d := d) (i := unit)
    (sub := sub) (ds := item.fields) (fs := fs) fieldRun
  cases first
  cases last
  let name := if tys.isEmpty then key else s!"{key}<{", ".intercalate shown}>"
  refine ⟨a.types.size,name,fs,rfl,?_,built⟩
  dsimp only at keep ⊢
  rw [Array.getElem?_modify,ite_eq_left rfl,keep.rows _ (by simp)]
  simp [name]

end

theorem FieldsBuilt.unique {fs} (built : FieldsBuilt fs) :
    (fs.map (·.name)).Nodup := by
  obtain ⟨d,ds,a,z,run⟩ := built
  suffices ∀ init a, (List.map Check.Field.name init).Nodup →
      (buildFields d ds init).run a = .ok (fs,z) → (fs.map (·.name)).Nodup from
    this [] a (by simp) run
  clear run
  induction ds with
  | nil =>
    intro init a good run
    simp only [buildFields,List.forIn_nil] at run
    cases run
    exact good
  | cons x ds ih =>
    intro init a good run
    simp only [buildFields,List.forIn_cons,bind_assoc] at run
    obtain ⟨step,u,head,tail⟩ := BodyHistory.bindRun run
    split at head
    · contradiction
    rename_i fresh
    obtain ⟨ty,m,_,ret⟩ := BodyHistory.bindRun head
    cases ret
    refine ih (init ++ [⟨x.name.text,ty⟩]) u ?_ ?_
    · rw [List.map_append,List.nodup_append]
      refine ⟨good,by simp,?_⟩
      intro y mem w one eq
      obtain ⟨f,hit,rfl⟩ := List.mem_map.mp mem
      have same : f.name = x.name.text := eq.trans (by simpa using one)
      exact fresh (List.any_eq_true.mpr ⟨f,hit,by simp [same]⟩)
    · simpa only [buildFields,bind_assoc] using tail

theorem FieldsBuilt.lookup {fs f x} (built : FieldsBuilt fs) (mem : f ∈ fs) (eq : x = f.name) :
    fs.find? (·.name == x) = some f := by
  have good := built.unique
  clear built
  induction fs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.find?_cons]
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp good
    rcases List.mem_cons.mp mem with rfl | later
    · simp [eq]
    have diff : y.name ≠ x := by
      rintro h
      exact fresh (List.mem_map.mpr ⟨f,later,eq.symm.trans h.symm⟩)
    have skip : (y.name == x) = false := by simp [diff]
    simp [skip,ih later rest]

/-- The caller only needs agreement between the checker and
translator on the declaration for each supplied field. -/
def OverrideReads (fs decls : List Check.Field) (gs : Families.Records.Entries) : Prop :=
  ∀ f ∈ fs, ∀ x e, gs.find? (·.1.text == f.name) = some (x,some e) →
    fs.find? (·.name == x.text) = some f ∧ decls.find? (·.name == x.text) = some f

theorem FieldsBuilt.reads {fs decls gs} (built : FieldsBuilt fs) (same : decls = fs) :
    OverrideReads fs decls gs := by
  subst decls
  intro f mem x e picked
  have matched := List.find?_some picked
  have text : x.text = f.name := eq_of_beq matched
  have first := built.lookup mem text
  exact ⟨first,first⟩

def BaseDescent (rs : RequestRoots st) (i : Nat) (Φ : FnTyEnv) (c : Cx) : Prop :=
  ∀ {j a e t k}, ValuePath rs c.deeper j a e t k → ∀ Δ, Descent rs i Φ Δ c.deeper

/-- The row used by the field loop survives all initializer checks
and any base expression. Only the later continuation needs a row law. -/
theorem Initializers.declaration {decls first gs a base id name fs}
    (steps : Initializers i decls first gs a)
    (row : ∃ owner, r.ty = .def_ owner ∧ first.types[owner]!.kind = .struct decls)
    (term : RowEnd i base r.ty a u)
    (stable : RetainsType u st r.ty) (ty : r.ty = .def_ id)
    (decl : st.types[id]? = some ⟨name,.struct fs⟩) : decls = fs := by
  obtain ⟨owner,raw,read⟩ := row
  have eq : owner = id := by simpa using raw.symm.trans ty
  subst owner
  have tables : BodyHistory.Pass.Tables first u := by
    cases base with
    | none =>
      change a = u at term
      exact term ▸ steps.progress.tables rfl
    | some x =>
      obtain ⟨_,term⟩ := term
      exact (steps.progress.tables rfl).trans (((BodyHistory.Pass.step i).exprAt _ _).tables term)
  rw [ty] at stable
  have kept : RetainsType first st (.def_ id) := fun k hit bound =>
    (stable k hit (Nat.lt_of_lt_of_le bound tables.size)).trans (tables.rows k bound)
  obtain ⟨_,later⟩ := kept.declaration read (by intro bad; contradiction)
  cases later.symm.trans decl
  rfl

theorem BodyUse.initializers {p args gs base fs d Δ cx id name}
    (here : BodyUse rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+2) Φ Γ c τ)
    (go : Descent rs i Φ Γ c) (plain : c.wantAtRec c.unit s = none)
    (full : ∀ x, (x,none) ∉ gs) (reads : ExplicitReads d c (n+2) fs gs base)
    (recording : LayoutRecording rs c) (under : ∀ x, base = some x → BaseDescent rs i Φ c)
    (ordinary : base = none → ∀ j, i = j+1 → ¬ BraceCtor (recordStart j p args gs w s) b j p w r u)
    (scope : (cx = c ∧ Δ = Γ) ∨ (∃ x, base = some x ∧ cx = c.deeper ∧ Δ = Γ.extend (c.temp "base") τ))
    (built : FieldsBuilt fs) (stable : RetainsType u c.st r.ty) (ty : r.ty = .def_ id)
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) :
    FieldValues Φ Δ cx n fs gs base.isSome := by
  have run := here.finish.body
  obtain ⟨j,rfl,decls,first,a,start,row,loop,all,term⟩ := recordInitializers run full ordinary
  have same := loop.declaration row term stable ty decl
  have agree := built.reads same (gs := gs)
  intro f mem t layout
  cases picked : gs.find? (·.1.text == f.name) with
  | none =>
    cases base with
    | some => rfl
    | none =>
      obtain ⟨x,e,hit⟩ := all rfl f (same.symm ▸ mem)
      rw [picked] at hit
      contradiction
  | some pair =>
    obtain ⟨x,_ | e⟩ := pair
    · trivial
    have layout : c.lay f.ty = .ok t := by rcases scope with ⟨rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> exact layout
    obtain ⟨final,hit⟩ := agree f mem x e picked
    have listed := List.mem_of_find?_eq_some picked
    obtain ⟨_,_,_,scan⟩ := reads.1 x e listed
    have room := ScanTrace.atTypeRoom scan
    obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp listed
    obtain ⟨m,g,h,q,pre,found,checked,rest⟩ := loop.cut
    cases Option.some.inj (found.symm.trans hit)
    have keep := (Initializers.cons found checked rest).before (recordPreserves run term)
    have lay : Front.lay st Front.layDepth f.ty = some t := by
      rw [← here.finalState]
      unfold Cx.lay at layout
      split at layout <;> try contradiction
      cases layout; assumption
    have shape : Front.lay st Front.layDepth h.ty = some t := by
      obtain ⟨_,_,_,_,trace⟩ := traceExpr checked
      exact trace.expectedLayout.trans lay
    have pos := Slot.initializer (c := c) (n := n+1) run start term pre found checked rest
    refine ⟨final,?_,?_⟩
    · intro nat
      have other : ¬ BVLiteral t e := by
        intro lit
        cases lit <;> exact bitLayoutNoNat lay nat
      have direct := VisitPath.argument here.path plain pos checked shape other
      have read := recording.argument direct here.finalState checked shape
      rcases scope with ⟨rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> exact read
    rw [show n-1 = n+1-2 by omega]
    have frame := here.toFrame.transport keep
    rcases scope with ⟨rfl,rfl⟩ | ⟨x,rfl,rfl,rfl⟩
    · exact (go.argument (Nat.le_succ _) ⟨_,_,_,_,_,_,here.path,plain,pos⟩
        frame checked shape (by omega)).2
    have fuel : n+1-2 = n+1-2-1+1 := by omega
    rw [fuel]
    by_cases lit : BVLiteral t e
    · exact lit.argument (go.bounds.slot ⟨_,_,_,_,_,_,here.path,plain,pos⟩ checked shape lit)
    have direct := VisitPath.argument here.path plain pos checked shape lit
    have path := VisitPath.heldField here.path plain pos direct
    exact ((under x rfl path _).ready (Nat.le_succ _) path (frame.temporary here.path.baseSpace)
      checked (fun _ _ _ _ => shape)).2

section
open BodyStmt.Guard (variantRun)

theorem CtorSource.declared {t i}
    (source : CtorSource z t i) (table : BodyStmt.Guard.Registry st)
    (same : RetainsType z st t) (globals : z.ctors = st.ctors) (clear : st.opaqueTys = []) :
    ∃ cs, DeclaredCtors st t cs ∧ i < cs.length := by
  rcases source with ⟨cs,read,bound⟩ | ⟨key,id,rfl,global⟩
  · have hit := variantRun z t
    rw [read] at hit
    exact ⟨cs,same.constructors clear hit bound,bound⟩
  · rw [globals] at global
    obtain ⟨cs,k,read,slot⟩ := table _ _ _ global
    have bound := (List.getElem?_eq_some_iff.mp slot).choose
    have hit := variantRun st (.def_ id)
    rw [read] at hit
    exact ⟨cs,(retainsTypeOfTables (.refl st) _).constructors clear hit bound,bound⟩

theorem BraceCtor.exclude {pre j p id name fs}
    (registry : BodyStmt.Guard.Registry st) (clear : st.opaqueTys = [])
    (stable : RetainsType u st r.ty) (globals : u.ctors = st.ctors)
    (ty : r.ty = .def_ id) (decl : st.types[id]? = some ⟨name,.struct fs⟩) :
    ¬ BraceCtor pre b j p w r u := by
  rintro ⟨a,m,k,last,_,hit,tables,_⟩
  have retained : RetainsType m st r.ty := fun i eq bound =>
    (stable i eq (Nat.lt_of_lt_of_le bound tables.size)).trans (tables.rows i bound)
  obtain ⟨cs,ctors,_⟩ := (ctorSource hit).declared registry retained (tables.globals.symm.trans globals) clear
  rw [ty] at ctors
  cases ctors with
  | variant _ row => rw [decl] at row; cases row

end

/-- The remaining facts concern declaration origin and preservation
of the type row after the body. -/
def RowWork (u : St) (n : Nat) (c : Cx) (s : Span) (raw : Check.Ty) (τ : Ty)
    (gs : Families.Records.Entries) (base : Option SExpr) : Prop :=
  ∀ {k id name fs ts}, n = k+1 → raw = .def_ id → τ = Front.tupTy ts →
    Families.Records.Layout c s id name fs ts → (gs ≠ [] ∨ (base = none ∧ fs ≠ [])) →
    FieldsBuilt fs ∧ UnlistedRows u c.st raw

/-- The spread check is the last action of a successful struct check.
Use the outer and inner preservation theorems at their common endpoint. -/
theorem BodyUse.spreadTerm {p args gs base}
    (here : BodyUse rs (i+1) b (.mk (.struct p args gs (some base)) s) w r u v z (n+2) Φ Γ c τ)
    (go : Descent rs i Φ Γ c) (plain : c.wantAtRec c.unit s = none) :
    ∃ a, trAt (n+1) Φ Γ c τ base = .ok a := by
  have run := here.finish.body
  obtain ⟨j,rfl,_,_,a,y,start,_,_,checked⟩ := spreadRun run
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  have shape : Front.lay st Front.layDepth y.ty = some τ := by
    obtain ⟨_,_,_,_,trace⟩ := traceExpr checked
    exact trace.expectedLayout.trans layout
  exact (go.argument (Nat.le_succ _) ⟨_,_,_,_,_,_,here.path,plain,.spread run start checked⟩
    (here.toFrame.transport (recordPreserves run ⟨_,checked⟩)) checked shape (Nat.succ_pos _)).2

theorem BodyUse.recordTerm {p args gs base}
    (here : BodyUse rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+1) Φ Γ c τ)
    (go : Descent rs i Φ Γ c) (history : TypeHistory rs c)
    (plain : c.wantAtRec c.unit s = none) (ordinary : ¬ Pending c r.ty (.struct p args gs base))
    (under : ∀ x, base = some x → BaseDescent rs i Φ c)
    (kids : RowWork u n c s r.ty τ gs base) :
    ∃ a, tr (n+1) Φ Γ c (.mk (.struct p args gs base) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨room,id,name,read,kind⟩ := (go.budget here.path).2.2.2
  change c.tyAtRec c.unit s = some (.def_ id) at read
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨_,inner⟩ := here.finish.inner
  have ty : r.ty = .def_ id := by
    rcases (history here.path inner).read (here.path.innerRecording here.selected inner)
      here.site (innerSlot inner) with hit | ⟨_,hit⟩
    · exact Option.some.inj (hit.symm.trans read)
    · have bad : some Check.Ty.nat = some (.def_ id) := hit.symm.trans read
      cases bad
  rcases kind with ⟨fs,decl,scan⟩ | ⟨cs,decl⟩
  case inr => exact False.elim (ordinary (.inl ⟨id,name,cs,ty,decl⟩))
  have visible : c.st.opaqueTys.contains id = false := by
    rw [here.finalState,here.path.noOpaque]; rfl
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [ty,← here.finalState] at layout
  obtain ⟨ts,rfl,types⟩ := recordTuple visible decl layout
  have row : Families.Records.Layout c s id name fs ts :=
    ⟨plain,by rw [Cx.checkTy,read]; rfl,by unfold Cx.lay; rw [layout]; rfl,decl,types⟩
  refine rowTerm row ?_ p args
  have full : ∀ x, (x,none) ∉ gs := fun x hit => ordinary (.inr ⟨x,hit⟩)
  obtain ⟨d,reads⟩ := scan plain full
  have spread : ∀ x, base = some x → ∃ a, trAt (k+1) Φ Γ c (Front.tupTy ts) x = .ok a := by
    rintro x rfl
    exact here.spreadTerm go plain
  refine RowValues.children ?_ reads full spread
  by_cases work : gs ≠ [] ∨ (base = none ∧ fs ≠ [])
  · obtain ⟨built,rest⟩ := kids rfl ty rfl row work
    have global := (here.path.facts here.selected).body here.finish.body
    rw [← here.finalState] at global
    have stable := global.toGlobalCtors.retains rest
    have branch : base = none → ∀ j, i = j+1 → ¬ BraceCtor (recordStart j p args gs w s) b j p w r u := by
      intro _ j _
      obtain ⟨_,_,checked⟩ := here.path.checkedModel
      obtain ⟨h⟩ := BodyHistory.checkedHistory checked
      have registry := BodyStmt.Guard.registered h here.selected
      have clear := here.path.noOpaque
      rw [← here.finalState] at registry clear
      exact BraceCtor.exclude registry clear stable global.globals ty decl
    have recording : LayoutRecording rs c := history.layouts here.selected go.budget
    have direct := here.initializers go plain full reads recording under branch
      (.inl ⟨rfl,rfl⟩) built stable ty decl
    cases base with
    | none => exact direct
    | some x =>
      intro a term
      exact ⟨fun _ => direct,fun _ => here.initializers go plain full reads recording under branch
        (.inr ⟨x,rfl,rfl,rfl⟩) built stable ty decl⟩
  have empty : gs = [] := Classical.byContradiction (fun h => work (.inl h))
  subst gs
  cases base with
  | none =>
    have absent : fs = [] := Classical.byContradiction (fun h => work (.inr ⟨rfl,h⟩))
    subst fs
    intro f mem
    cases mem
  | some x =>
    intro a term
    exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

/-- Only omitted queued methods with formula return syntax need a fallback argument. -/
theorem PrefixVacancy.untyped {sp : Span} (vacant : PrefixVacancy c b sp)
    (fallback : b.inMono = true → Registry.FormulaOverlap c.st c.key c.unit sp →
      c.st.tyAt.get? (c.unit,sp.lo,sp.hi) = none) :
    c.tyAtRec c.unit sp = none := by
  rw [Cx.tyAtRec,vacant.keyed]
  cases mode : b.inMono with
  | false => exact vacant.plain mode
  | true =>
    apply Classical.byContradiction
    intro present
    exact present (fallback mode (vacant.overlap mode present))

/-- The active type slot and the absence of a shadowing instance
entry follow from the enclosing visit. What remains is the ordinary
fallback for omitted queued methods with formula return syntax. -/
def SkippedWrites (rs : RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b op l r sp w n}, VisitPath rs c false i b (.mk (.binary op l r) sp) w n →
    Arithmetic op →
    b.inMono = true → Registry.FormulaOverlap c.st c.key c.unit sp →
    c.st.tyAt.get? (c.unit,sp.lo,sp.hi) = none

theorem flatOfWrites (selected : BodyLimits.roots st = .ok rs)
    (sites : VisitSites rs c) (writes : SkippedWrites rs c) : FlatArithmetic rs c := by
  intro i b op l r sp w n path kind
  have vacant := VisitSites.arithmetic sites selected path kind
  have absent := vacant.untyped (writes path kind)
  exact ⟨vacant.uncoerced absent,by rw [bvAt,absent]; rfl⟩

/-- A skipped Boolean prefix needs only the ordinary coercion slot,
even when the corresponding ordinary type slot is occupied. -/
def BooleanFallback (rs : RequestRoots st) (c : Cx) : Prop :=
  ∀ {i b op l r sp w n z},
    VisitPath rs c false (i+4) b (.mk (.binary op l r) sp) w n →
    (op = .and ∨ op = .or) → Spine op i (i+4) b (.mk (.binary op l r) sp) z →
    b.inMono = true → Registry.FormulaOverlap c.st c.key c.unit sp →
    c.st.wantAt.get? (c.unit,sp.lo,sp.hi) = none

theorem PrefixVacancy.noMeet {sp : Span} (vacant : PrefixVacancy c b sp)
    (typed : CoercionsTyped c.st)
    (fallback : b.inMono = true → Registry.FormulaOverlap c.st c.key c.unit sp →
      c.st.wantAt.get? (c.unit,sp.lo,sp.hi) = none) :
    c.wantAtRec c.unit sp = none := by
  have keyed := mt (typed.2 (c.key,c.unit,sp.lo,sp.hi)) (by simpa using vacant.keyed)
  simp only [Cx.wantAtRec,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_eq_none keyed,
    Option.orElse]
  apply Classical.byContradiction
  intro hit
  have present : c.st.tyAt.get? (c.unit,sp.lo,sp.hi) ≠ none := by
    intro empty
    have none := mt (typed.1 (c.unit,sp.lo,sp.hi)) (by simpa using empty)
    exact hit (by simp [none])
  cases mode : b.inMono with
  | false => exact present (vacant.plain mode)
  | true => exact hit (by simpa using fallback mode (vacant.overlap mode present))

theorem booleanOfWrites (selected : BodyLimits.roots st = .ok rs)
    (sites : VisitSites rs c) (state : c.st = st) (writes : BooleanFallback rs c) :
    FlatBoolean rs c := by
  intro i b op l r sp w n z path flat tree
  obtain ⟨_,_,checked⟩ := path.checkedModel
  exact (VisitSites.boolean sites selected path flat).noMeet
    (by rw [state]; exact Coercion.checked checked) (writes path flat tree)

section
open BodyHistory BodyHistory.Slots

/-- Endpoints for the shared traversal. It suffices to preserve one
ordinary observation from resolution to the end of the second drain. -/
def OrdinaryFrame (read : St → Nat → Span → Option Check.Ty) (st : St) : Prop :=
  ∀ {g m} {w : History g m st} (p : Phases w) (unit : Nat) (sp : Span),
    let k := quiet ⟨unit,none,sp,none,none⟩
    Registry.SignatureSupport k st → Registry.RegisteredBodySupport k st →
    Registry.DirectWritesApart k w → read p.drained unit sp = read w.source unit sp

def ordinaryType (s : St) (j : Nat) (sp : Span) := s.tyAt.get? (j,sp.lo,sp.hi)
def ordinaryWant (s : St) (j : Nat) (sp : Span) := s.wantAt.get? (j,sp.lo,sp.hi)

/-- Even a nested declaration which switches recording tables must
restore the caller's mode before the intrinsic result is stamped. -/
theorem intrinsicMode (body : (Check.exprBodyAt i e w).run b = .ok (r,u)) :
    Mode.ofState u = Mode.ofState b := by
  have saved := ((Lexical.step i).exprBodyAt e w false b ⟨rfl,rfl⟩ body).2
  have cur := (((Pass.step i).exprBodyAt e w).run (b := true) body).cur
  obtain ⟨owner,flags⟩ := Prod.mk.inj saved
  obtain ⟨mono,syn⟩ := Prod.mk.inj flags
  simp only [Mode.ofState,cur,owner,mono,syn]

set_option maxHeartbeats 1000000 in
/-- Intrinsic recording preserves the recording mode and destination
table. Only an ordinary stamp can change the ordinary type table. -/
private theorem innerWrites {m : St}
    (body : (Check.exprBodyAt i e w).run b = .ok (r,u))
    (inner : (Check.exprInnerAt (i+1) e w).run b = .ok (r,m)) :
    Mode.ofState m = Mode.ofState u ∧ m.wantAt = u.wantAt ∧
    (m.tyAt = u.tyAt ∨ (u.inMono || u.synthetic) = false ∧
      m.tyAt = u.tyAt.insert (u.cur,e.sp.lo,e.sp.hi) r.ty) := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at inner
  dsimp only at inner
  cases recOn : u.record <;> cases inst : u.inMono <;> cases syn : u.synthetic
  all_goals
    repeat' first
      | split at inner
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          Check.unit,pure_bind,recOn,inst,syn,Bool.false_and,Bool.true_and,Bool.false_or,
          Bool.true_or,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at inner
  all_goals
    cases inner <;> refine ⟨by simp only [Mode.ofState, *],rfl,?_⟩
    all_goals first | exact .inl rfl | exact .inr ⟨by simp [*],rfl⟩

/-- The value suffix starts at the state returned by exprBodyAt.
It preserves ordinary recordings even at the very same unit and span
when the recording mode is keyed. -/
theorem Trace.keyedOrdinary (trace : Trace i b e w r u v z)
    (keyed : (u.inMono || u.synthetic) = true) :
    z.tyAt = u.tyAt ∧ z.wantAt = u.wantAt := by
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  obtain ⟨mode,ty,want⟩ := RecordingFrame.specializedStamp trace.body inner keyed
  obtain ⟨ty',want'⟩ := RecordingFrame.specializedExpected meet mode
  exact ⟨ty'.trans ty,want'.trans want⟩

private theorem ordinaryApart {a : Address}
    (body : (Check.exprBodyAt i e w).run b = .ok (r,u))
    (plain : a.owner = none) (supported : Good (⟨a,Mode.ofState u⟩ : Focus) e)
    (ordinary : (u.inMono || u.synthetic) = false) :
    (u.cur,e.sp.lo,e.sp.hi) ≠ (a.unit,a.span.lo,a.span.hi) := by
  have real : e.k ≠ .hole := by
    intro bad
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ => rw [Check.exprBodyAt.eq_def] at body; dsimp only at body; rw [bad] at body; contradiction
  intro eq
  obtain ⟨unit,span⟩ := Prod.mk.inj eq
  apply Good.span supported real ⟨unit,by simp [Mode.owner,Mode.ofState,ordinary,plain]⟩
  exact congrArg (fun p => Span.mk p.1 p.2) span

/-- Paired operands and bit-vector probes can finish at the intrinsic
stamp. This does not require any successful expected-value check. -/
theorem ordinaryInner {a : Address} {m : St}
    (body : (Check.exprBodyAt i e w).run b = .ok (r,u))
    (inner : (Check.exprInnerAt (i+1) e w).run b = .ok (r,m))
    (plain : a.owner = none) (supported : Good (⟨a,Mode.ofState u⟩ : Focus) e) :
    Mode.ofState m = Mode.ofState u ∧
    ordinaryType m a.unit a.span = ordinaryType u a.unit a.span ∧
    ordinaryWant m a.unit a.span = ordinaryWant u a.unit a.span := by
  obtain ⟨same,want,write⟩ := innerWrites body inner
  refine ⟨same,?_,by simp [ordinaryWant,want]⟩
  rcases write with ty | ⟨ordinary,ty⟩
  · simp [ordinaryType,ty]
  · have ne := ordinaryApart body plain supported ordinary
    simp only [ordinaryType,ty,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,
      beq_iff_eq,ne,↓reduceIte]

/-- The successful sibling join can coerce both returned values.
Its final state still has the observations from before the stamp. -/
theorem ordinarySibling {a : Address} {l p q : V}
    (run : (Check.pairRhsAt i l e).run b = .ok ((p,q),z)) (plain : a.owner = none) :
    ∃ d x t, i = d+2 ∧
      (Check.exprBodyAt d e (some (Check.siblingTy l.ty))).run b = .ok (x,t) ∧
      Mode.ofState z = Mode.ofState t ∧
      (Good (⟨a,Mode.ofState t⟩ : Focus) e →
        ordinaryType z a.unit a.span = ordinaryType t a.unit a.span ∧
        ordinaryWant z a.unit a.span = ordinaryWant t a.unit a.span) := by
  cases i with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ i =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨x,m,inner,join⟩ := bindRun run
    cases i with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ d =>
      obtain ⟨t,body⟩ := innerRun inner
      rw [joinedState join]
      exact ⟨d,x,t,rfl,body,(innerWrites body inner).1,
        fun supported => (ordinaryInner body inner plain supported).2⟩

/-- Per-value condition for the committed interval traversal. A keyed
stamp can share its coordinates with an ordinary observation. -/
def OrdinarySite (j : Nat) (sp : Span) (u : St) (e : SExpr) : Prop :=
  (u.inMono || u.synthetic) = true ∨ (u.cur,e.sp.lo,e.sp.hi) ≠ (j,sp.lo,sp.hi)

/-- The pilot's direct descent supplies source span separation alone. -/
theorem OrdinarySite.other {j sp} (apart : e.sp ≠ sp) : OrdinarySite j sp u e := by
  right
  intro eq
  exact apart (congrArg (fun p => Span.mk p.1 p.2) (Prod.mk.inj eq).2)

/-- The body may temporarily visit another unit or recording owner.
Use its entry support at the actual stamping point. -/
theorem OrdinarySite.ofBody {a : Address}
    (body : (Check.exprBodyAt i e w).run b = .ok (r,u))
    (plain : a.owner = none) (supported : Good (⟨a,Mode.ofState b⟩ : Focus) e) :
    OrdinarySite a.unit a.span u e := by
  rw [← intrinsicMode body] at supported
  cases keyed : (u.inMono || u.synthetic) with
  | true => exact .inl keyed
  | false => exact .inr (ordinaryApart body plain supported keyed)

/-- One interval can carry the ordinary type and coercion together. -/
def ordinaryPair (j : Nat) (sp : Span) (s : St) :=
  (ordinaryType s j sp,ordinaryWant s j sp)

theorem Trace.ordinaryPairEq {j sp} (trace : Trace i b e w r u v z)
    (site : OrdinarySite j sp u e) : ordinaryPair j sp z = ordinaryPair j sp u := by
  rcases site with keyed | ne
  · obtain ⟨ty,want⟩ := trace.keyedOrdinary keyed
    simp [ordinaryPair,ordinaryType,ordinaryWant,ty,want]
  · have other := trace.otherSite (key := "") (u := j) (sp := sp) ne
    exact congrArg (fun x => (x.1,x.2.2.1)) other

/-- Use actual mode support for both observations. A direct site
must be disjoint only when it can write the ordinary table. -/
theorem Trace.ordinarySuffix {a : Address} (trace : Trace i b e w r u v z)
    (plain : a.owner = none) (supported : Good (⟨a,Mode.ofState u⟩ : Focus) e) :
    ordinaryType z a.unit a.span = ordinaryType u a.unit a.span ∧
    ordinaryWant z a.unit a.span = ordinaryWant u a.unit a.span := by
  rw [intrinsicMode trace.body] at supported
  exact Prod.mk.inj (trace.ordinaryPairEq (.ofBody trace.body plain supported))

namespace Ordinary
open BodyHistory.RecordingFrame
open _root_.Surface.Check (M)
variable {a : Address} {j : Nat} {sp : Span}

/-- Delegate whole calls only with pointwise preservation at the
actual start state. For value suffixes, allow keyed writes as well
as writes whose coordinates differ. -/
def policy (j : Nat) (sp : Span) : Policy :=
  ordinaryPolicy j sp (fun f s => ∀ ⦃x t⦄,
    f.run s = .ok (x,t) → ordinaryPair j sp t = ordinaryPair j sp s)

theorem keep (interval : CommittedInterval (policy j sp) b z) :
    ordinaryPair j sp z = ordinaryPair j sp b := by
  refine frame (p := policy j sp) (slot := ordinaryPair j sp) ⟨fun run ok => ok run,?_⟩ interval
  intro _ _ _ _ _ _ _ _ _ visit _ _ site
  exact visit.ordinaryPairEq (Or.symm site)

/-- Close a value interval from its body interval and caller support.
The entry mode is sufficient even when the body crosses declarations. -/
theorem finish (trace : Trace i b e w r u v z) (plain : a.owner = none)
    (supported : Good (⟨a,Mode.ofState b⟩ : Focus) e)
    (before : CommittedInterval (policy a.unit a.span) b u) :
    CommittedInterval (policy a.unit a.span) b z :=
  complete trace before (fun _ _ => Or.symm (OrdinarySite.ofBody trace.body plain supported))

/-- Use the shared direct recursion once for both observations. -/
theorem direct {leaf : SExpr → Prop} (shape : Direct leaf e)
    (base : ∀ {x i w}, leaf x → Good (localFocus sp) x →
      RecordingFrame.Keeps (policy j sp) (Check.exprAt i x w))
    (source : Good (localFocus sp) e)
    (run : (Check.exprAt i e w).run b = .ok (v,z)) :
    ordinaryPair j sp z = ordinaryPair j sp b :=
  keep (shape.keeps base (fun apart => Or.symm (OrdinarySite.other apart)) source run)

/-- Exercise the shared registration and committed-block rules at
an omitted method's ordinary address. Selection supplies injective
spans and declaration uniqueness for the three registry facts. -/
theorem overlapSources {g m key} {w : History g m st} (p : Phases w)
    (overlap : Registry.FormulaOverlap st key j sp)
    (selected : BodyLimits.roots st = .ok rs) :
    let k := quiet ⟨j,none,sp,none,none⟩
    AtRegistration k w.source st ∧
    ∀ v ∈ w.visits, ∀ q, blockAt v = some q →
      RecordingFrame.RegisteredBodySupport k q.start ∧
      Good (⟨k.key,Slots.localMode v.job q.key⟩ : Focus) q.item.body := by
  let k := quiet ⟨j,none,sp,none,none⟩
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have sig := overlap.signatureSupport (k := k) inj rfl rfl
  have bodies := overlap.registeredBodySupport (k := k) inj rfl rfl
  have apart := overlap.directWritesApart (k := k) p uniq rfl rfl
  obtain ⟨start,blocks⟩ := ordinarySources p (k := k) rfl (Entries.ofRegistry sig) bodies apart
  refine ⟨start,?_⟩
  intro v mem q hit
  exact ⟨registeredBodies (bodies.table (Registry.blockIndex p mem hit).2.2.2),
    blocks v mem q hit⟩

/-- Supply the shared traversal at the actual start of any committed
block. Impl entries expose signatures, and only formula registrations
expose executable bodies. The block itself uses its installed mode. -/
theorem blockInputs {g m} {w : History g m st} (p : Phases w)
    {k : Focus} (plain : k.key.owner = none)
    (sig : Registry.SignatureSupport k st) (bodies : Registry.RegisteredBodySupport k st)
    (apart : Registry.DirectWritesApart k w)
    {v : Visit} (mem : v ∈ w.visits) {q : BodyHistory.Block} (hit : blockAt v = some q) :
    (∀ name xs, q.start.genericImpls.get? name = some xs →
      ∀ j imp, (j,imp) ∈ xs → RecordingFrame.SignatureSupport (k.home j) imp) ∧
    (∀ j imp, (j,imp) ∈ q.start.builtinImpls → RecordingFrame.SignatureSupport (k.home j) imp) ∧
    RecordingFrame.RegisteredBodySupport k q.start ∧
    Good (⟨k.key,Mode.ofState q.start⟩ : Focus) q.item.body := by
  have idx := Registry.blockIndex p mem hit
  obtain ⟨generic,builtin⟩ := sig.registries idx
  exact ⟨generic,builtin,registeredBodies (bodies.table idx.2.2.2),apart.committed plain mem hit⟩

/-- Model lowering runs after the first drain, in unit zero. The
source of the settings and imports is stable, but the registries must
be taken from the state after the drain. -/
theorem modelInputs {g m} {w : History g m st} (p : Phases w)
    {k : Focus} (sig : Registry.SignatureSupport k st)
    (bodies : Registry.RegisteredBodySupport k st) :
    let s := {p.defined with cur := 0}
    Good (k.home 0) s.model.entries ∧
    (∀ j, Good (k.home j) s.units[j]!.used) ∧
    (∀ name xs, s.genericImpls.get? name = some xs →
      ∀ j imp, (j,imp) ∈ xs → RecordingFrame.SignatureSupport (k.home j) imp) ∧
    (∀ j imp, (j,imp) ∈ s.builtinImpls → RecordingFrame.SignatureSupport (k.home j) imp) ∧
    RecordingFrame.RegisteredBodySupport k s := by
  have idx := (Registry.firstDrain p (Registry.registered p)).1
  obtain ⟨generic,builtin⟩ := sig.registries idx
  have env := (Pass.model p).env.trans (Pass.logs p).2.1.env
  have model : st.model = p.defined.model := congrArg BodyLimits.Cache.Source.model env.input
  obtain ⟨settings,imports⟩ := sig.resolved w
  rw [model] at settings
  rw [env.units] at imports
  exact ⟨Good.settings settings,imports,generic,builtin,registeredBodies (bodies.table idx.2.2.2)⟩

/-- A formula lookup switches the source unit but inherits the caller's
recording flags. An ordinary address can be live there only if it was
live at the registered declaration's home. -/
theorem formulaTail {k : Focus} {name f fair j}
    (plain : k.key.owner = none)
    (calls : RecordingFrame.RegisteredBodySupport k b)
    (hit : b.callables.get? name = some (.formula f fair j)) :
    Good (⟨k.key,Mode.ofState {b with cur := j}⟩ : Focus) (Check.blockTail f.body) := by
  have tail := Good.blockTail (calls name f fair j hit)
  rcases tail with hole | away
  · exact .inl hole
  · exact .inr fun live => away ⟨live.1,plain.symm⟩

private theorem changeUnit (j unit : Nat) (sp : Span) (s : St) :
    CommittedInterval (policy j sp) s {s with cur := unit} := by
  refine .checked (f := (modify fun (t : St) => {t with cur := unit} : M Unit)) (y := ()) rfl ?_
  intro x t run
  cases run
  rfl

/-- Only the inner call can change these two observations. The checker
restores the unit while retaining any newly registered instances. -/
theorem inUnit {α : Type} {work : M α} {x : α} {unit : Nat}
    (run : (Check.inUnit unit work).run b = .ok (x,z))
    (inside : ∀ {t}, work.run {b with cur := unit} = .ok (x,t) →
      CommittedInterval (policy j sp) {b with cur := unit} t) :
    CommittedInterval (policy j sp) b z := by
  obtain ⟨t,body,rfl⟩ := Pass.inUnitEffect run
  exact .seq (changeUnit _ _ _ _) (.seq (inside body) (changeUnit _ _ _ _))

/-- Both temporal and fairness calls run the registered tail at its
own unit. Give the child its actual input registry and source support. -/
theorem formula {α : Type} {work : SExpr → M α} {x : α} {k : Focus}
    {name f fair unit} (plain : k.key.owner = none)
    (bodies : Registry.RegisteredBodySupport k st) (idx : Registry.Indexed st b)
    (hit : b.callables.get? name = some (.formula f fair unit))
    (run : (Check.inUnit unit (work (Check.blockTail f.body))).run b = .ok (x,z))
    (inside : ∀ {t}, let s := {b with cur := unit}
      Registry.Indexed st s → Good (⟨k.key,Mode.ofState s⟩ : Focus) (Check.blockTail f.body) →
      (work (Check.blockTail f.body)).run s = .ok (x,t) →
      CommittedInterval (policy k.key.unit k.key.span) s t) :
    CommittedInterval (policy k.key.unit k.key.span) b z := by
  have calls : RecordingFrame.RegisteredBodySupport k b :=
    registeredBodies (bodies.table idx.2.2.2)
  exact inUnit run (fun step => inside idx (formulaTail plain calls hit) step)

private theorem qualifyState {p : _root_.Surface.Path} {name : String}
    (run : (Check.qualify p).run b = .ok (name,z)) : z = b := by
  simp only [Check.qualify,Check.scopedPath,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at run
  repeat' first | split at run
                | simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at run
                | (cases run; rfl)

private theorem resolution {r : Check.Res} {pos : Span}
    (run : (Check.noteRes pos r).run b = .ok ((),z)) :
    CommittedInterval (policy j sp) b z := by
  refine .checked run ?_
  intro x t hit
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at hit
  repeat' first | split at hit | (cases hit; rfl)

/-- A fairness path records the resolved name before re-entering the
registered body. Only the tail check needs the smaller fuel hypothesis. -/
theorem fairnessPath {k : Focus} {p : _root_.Surface.Path} {pos : Span}
    {state : Check.Ty} {depth : Nat} (plain : k.key.owner = none)
    (bodies : Registry.RegisteredBodySupport k st) (idx : Registry.Indexed st b)
    (run : (Check.fairnessInAt (i+1) (.mk (.path p) pos) state depth).run b = .ok ((),z))
    (child : ∀ {s t x}, Registry.Indexed st s → Good (⟨k.key,Mode.ofState s⟩ : Focus) x →
      (Check.fairnessInAt i x state (depth+1)).run s = .ok ((),t) →
      CommittedInterval (policy k.key.unit k.key.span) s t) :
    CommittedInterval (policy k.key.unit k.key.span) b z := by
  rw [Check.fairnessInAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  split at run
  · contradiction
  obtain ⟨name,_,read,rest⟩ := bindRun run
  cases qualifyState read
  obtain ⟨⟨⟩,t,stamp,next⟩ := bindRun rest
  refine .seq (resolution stamp) ?_
  have after := Registry.Safe.noteRes _ _ idx stamp
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at next
  split at next
  · rename_i item unit hit
    exact formula (work := fun x => Check.fairnessInAt i x state (depth+1))
      plain bodies after hit next (fun known support ok => child known support ok)
  · contradiction

/-- A temporal path either returns a predicate result without executing
its definition, or descends through a registered formula. -/
theorem temporalPath {k : Focus} {p : _root_.Surface.Path} {pos : Span}
    {state : Check.Ty} {depth : Nat} {around changes result} (plain : k.key.owner = none)
    (bodies : Registry.RegisteredBodySupport k st) (idx : Registry.Indexed st b)
    (run : (Check.temporalAt (i+1) (.mk (.path p) pos) state depth around changes).run b =
      .ok (result,z))
    (temporal : ∀ {s t x}, Registry.Indexed st s → Good (⟨k.key,Mode.ofState s⟩ : Focus) x →
      (Check.temporalAt i x state (depth+1) around changes).run s = .ok (result,t) →
      CommittedInterval (policy k.key.unit k.key.span) s t)
    (fair : ∀ {s t x}, Registry.Indexed st s → Good (⟨k.key,Mode.ofState s⟩ : Focus) x →
      (Check.fairAt i x state (depth+1)).run s = .ok (result,t) →
      CommittedInterval (policy k.key.unit k.key.span) s t) :
    CommittedInterval (policy k.key.unit k.key.span) b z := by
  rw [Check.temporalAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  split at run
  · contradiction
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨name,_⟩,read,next⟩ := bindResult run
  cases qualifyState read
  split at next
  · repeat' first | split at next | contradiction | (cases next; exact .empty)
  · rename_i item unit hit
    exact formula (work := fun x => Check.temporalAt i x state (depth+1) around changes)
      plain bodies idx hit next (fun known support ok => temporal known support ok)
  · rename_i item unit hit
    exact formula (work := fun x => Check.fairAt i x state (depth+1))
      plain bodies idx hit next (fun known support ok => fair known support ok)
  · contradiction

/-- Removing the head of the queue preserves both observations.
The remaining entries retain their original method provenance. -/
theorem pop {mb ms} (head : b.pending = mb :: ms) :
    Carries (policy j sp) (Registry.Indexed st) b {b with pending := ms} := by
  intro idx
  refine ⟨(idx.pop head).2,.checked
    (f := (modify fun (s : St) => {s with pending := ms} : M Unit)) (y := ()) rfl ?_⟩
  intro x t run
  cases run
  rfl

/-- Reduce both ordinary observations to the local runs. Registration
supplies the setup cut, lowering starts with the first drain's registry,
and jobs receive support at their own installed block mode. -/
theorem scheduled {g m} {w : History g m st} (p : Phases w)
    {k : Focus} (plain : k.key.owner = none)
    (sig : Registry.SignatureSupport k st) (bodies : Registry.RegisteredBodySupport k st)
    (apart : Registry.DirectWritesApart k w)
    (setup : AtRegistration k w.source st →
      CommittedInterval (policy k.key.unit k.key.span) w.source p.declared)
    (model : ∀ {t}, let s := {p.defined with cur := 0}
      Registry.Indexed st s → Good (k.home 0) s.model.entries →
      (∀ u, Good (k.home u) s.units[u]!.used) →
      (Check.lowerModel false).run s = .ok (p.info,t) →
      CommittedInterval (policy k.key.unit k.key.span) s t)
    (job : ∀ v ∈ w.visits, Completed v → Registry.Indexed st v.before →
      (∀ q, blockAt v = some q → Good (⟨k.key,Slots.localMode v.job q.key⟩ : Focus) q.item.body) →
      CommittedInterval (policy k.key.unit k.key.span) v.before v.after) :
    ordinaryPair k.key.unit k.key.span p.drained =
      ordinaryPair k.key.unit k.key.span w.source := by
  apply keep
  refine ordinarySchedule (p := p) (ready := Registry.Indexed st) plain
    (Entries.ofRegistry sig) bodies apart ?_ ?_
  · intro atReg
    refine ⟨⟨Registry.registered p,setup atReg⟩,fun _ _ _ head => pop head,?_⟩
    intro idx
    refine ⟨Registry.Safe.inUnit (Registry.Safe.lowerModel _) idx p.model,inUnit p.model ?_⟩
    obtain ⟨settings,imports,_⟩ := modelInputs p sig bodies
    exact fun run => model idx settings imports run
  · intro v mem done support idx
    exact ⟨Registry.Safe.job v.job idx done,job v mem done idx support⟩

private theorem keyState {job : Job} {key : String}
    (run : job.key.run b = .ok (key,z)) : z = b := by
  cases job with
  | instanceOf => cases run; rfl
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    have read := Pass.keyRun b (o,i,f)
    change (Check.callableKey o f i).run b = _ at read run
    rw [read] at run
    cases run; rfl

private theorem locally {v : Visit} (done : Completed v) :
    ∃ t, v.job.definition.run (v.job.localState v.before) = .ok ((),t) ∧
      ordinaryPair j sp v.after = ordinaryPair j sp t := by
  obtain ⟨job,s,t⟩ := v
  cases job with
  | ordinary u hdr =>
    obtain ⟨o,i,f⟩ := hdr
    obtain ⟨z,ok,rfl⟩ := Pass.inUnitEffect (i := u) (f := Check.defineCallable o i f)
      (s := s) (t := t) (a := ()) done
    exact ⟨z,ok,rfl⟩
  | instanceOf mb =>
    obtain ⟨z,eq,rfl⟩ := Pass.inUnitEffect (i := mb.unit)
      (f := Check.withSubst mb.subst (Check.defineMono mb)) (s := s) (t := t) (a := ()) done
    simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
      StateT.run_pure] at eq
    obtain ⟨⟨_,y⟩,good,last⟩ := bindResult eq
    cases last
    exact ⟨y,Pass.uncatch good (fun _ => ⟨_,rfl⟩),rfl⟩

/-- A job without a callable signature returns immediately. Otherwise
only owner resolution and the actual marked block can change a slot. -/
theorem visit {v : Visit} (done : Completed v)
    (owner : ∀ {key sig o y},
      lookup v = .ok (key,some sig,v.job.localState v.before) →
      v.job.owner.run (v.job.localState v.before) = .ok (o,y) →
      CommittedInterval (policy j sp) (v.job.localState v.before) y)
    (block : ∀ q, blockAt v = some q → ∀ {t},
      (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      CommittedInterval (policy j sp) q.start t) :
    CommittedInterval (policy j sp) v.before v.after := by
  refine .checked (f := v.job.check) (y := ()) done ?_
  intro x t same
  rw [show v.job.check.run v.before = .ok ((),v.after) from done] at same
  cases same
  obtain ⟨z,run,out⟩ := locally (j := j) (sp := sp) done
  rw [out,show ordinaryPair j sp v.before = ordinaryPair j sp (v.job.localState v.before)
    from by cases v.job <;> rfl]
  rw [dispatch_eq,dispatch] at run
  obtain ⟨key,b,read,callRun⟩ := bindRun run
  cases keyState read
  rw [StateT.run_bind,StateT.run_get,pure_bind] at callRun
  dsimp only at callRun
  let s := v.job.localState v.before
  have atKey : lookup v = .ok (key,signature (s.callables.get? key),s) := by
    rw [lookup,read,okBind]; rfl
  cases hs : signature (s.callables.get? key) with
  | none =>
    rw [hs] at callRun
    cases callRun
    rfl
  | some sig =>
    rw [hs] at callRun atKey
    unfold call at callRun
    obtain ⟨o,y,resolve,h₁⟩ := bindRun callRun
    obtain ⟨args,u,pars,h₂⟩ := bindRun h₁
    cases parametersUnchanged pars
    let q : BodyHistory.Block := ⟨key,v.job.item,sig,{v.job.mark key y with selfTy? := o,body := args}⟩
    have hit : blockAt v = some q := by
      rw [blockAt,atKey]
      change (enter v.job key sig (v.job.localState v.before)).toOption = _
      simp only [enter,resolve,okBind,pars]; rfl
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at h₂
    obtain ⟨⟨⟩,a,inside,clear⟩ := bindRun h₂
    simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at inside
    obtain ⟨⟨_,b'⟩,called,reset⟩ := bindResult inside
    cases reset
    have nested := Pass.uncatch called (fun _ => ⟨_,rfl⟩)
    simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
      pure_bind,StateT.run_pure] at nested
    obtain ⟨⟨_,d⟩,ran,reset⟩ := bindResult nested
    cases reset
    have actual := Pass.uncatch ran (fun _ => ⟨_,rfl⟩)
    have before := keep (owner atKey resolve)
    have checked := keep (block q hit actual)
    have start : ordinaryPair j sp q.start = ordinaryPair j sp y := by
      simp only [q]; cases v.job <;> rfl
    have finish : ordinaryPair j sp z = ordinaryPair j sp d := by
      cases h : v.job <;> rw [h] at clear <;> cases clear <;> rfl
    exact finish.trans (checked.trans (start.trans before))

/-- A nominal row resolves immediately to its own id. This is the
value consumed when initializing the receiver parameter list. -/
theorem nominalOwner {key : String} {id n : Nat} {name : Ident}
    (hit : b.names.get? key = some (.def_ id)) :
    (Check.typeNamedAt (n+1) key name).run b = .ok (.def_ id,b) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = (checkDepth - 1) + 1 := by decide
  rw [steps,List.range'_succ,List.forIn_cons]
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,StateT.run_pure,
    pure_bind,hit,List.foldl_nil,List.contains_nil,Bool.not_false,↓reduceIte]
  rw [List.filter_eq_self.mpr (by simp)]
  rfl

theorem namedReceiver {name : Ident} {id}
    (hit : b.names.get? (b.units[b.cur]!.pre ++ name.text) = some (.def_ id)) :
    (Check.namedType name).run b = .ok (.def_ id,b) := by
  unfold Check.namedType
  rw [show checkDepth = (checkDepth - 2) + 1 + 1 from rfl,Check.namedTypeAt.eq_def]
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind]
  exact nominalOwner hit

private theorem ownerRead {key : String} {name : Ident} {ty : Check.Ty} {n : Nat}
    (ready : ∀ te u, b.names.get? key = some (.alias te u) →
      ∃ t, b.aliasTys.get? key = some t)
    (run : (Check.typeNamedAt (n+1) key name).run b = .ok (ty,z)) : z = b := by
  cases hit : b.names.get? key with
  | some row =>
    cases row with
    | alias te u =>
      obtain ⟨_,cache⟩ := ready te u hit
      rw [Pass.aliasCached hit cache name n] at run
      cases run; rfl
    | def_ id =>
      rw [nominalOwner hit] at run
      cases run; rfl
  | none =>
    rw [Check.typeNamedAt.eq_def] at run
    dsimp only at run
    erw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
    have steps : ([:checkDepth] : Std.Legacy.Range).size = (checkDepth - 1) + 1 := by decide
    rw [steps,List.range'_succ,List.forIn_cons] at run
    simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,
      pure_bind,hit,Check.q,Check.unit] at run
    split at run
    · have scalar : ∃ t, (Check.scalarType? name.text).run b = .ok (t,b) := by
        simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
          StateT.run_pure,pure_bind]
        split <;> exact ⟨_,rfl⟩
      obtain ⟨t,read⟩ := scalar
      cases t <;> simp only [StateT.run_bind,read,okBind,StateT.run_modify,StateT.run_pure,
        pure_bind,List.foldl_nil,List.contains_nil,Bool.not_false,↓reduceIte] at run
      · contradiction
      · rw [List.filter_eq_self.mpr (by simp)] at run
        cases run; rfl
    · contradiction

/-- Apply the shared named-owner rule with a smaller case. Only
an alias missing at the qualified key can enter type evaluation.
A cache entry for the same spelling in another unit does not count. -/
theorem named {a : Address}
    (miss : ∀ {u s t name ty}, Active (quiet a u) s →
      (Check.namedType name).run s = .ok (ty,t) →
      let key := s.units[s.cur]!.pre ++ name.text
      ∀ te home, s.names.get? key = some (.alias te home) →
        s.aliasTys.get? key = none →
        Active (quiet a u) t ∧ CommittedInterval (policy a.unit a.span) s t) :
    Named (policy a.unit a.span) a := by
  intro u s t name ty active run
  let key := s.units[s.cur]!.pre ++ name.text
  by_cases ready : ∀ te home, s.names.get? key = some (.alias te home) →
      ∃ x, s.aliasTys.get? key = some x
  · unfold Check.namedType at run
    rw [show checkDepth = (checkDepth - 2) + 1 + 1 from rfl,Check.namedTypeAt.eq_def] at run
    simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at run
    obtain rfl := ownerRead (n := checkDepth - 2) (name := name) ready run
    exact ⟨active,.empty⟩
  · apply Classical.byContradiction
    intro bad
    apply ready
    intro te home hit
    cases h : s.aliasTys.get? key with
    | none => exact False.elim (bad (miss active run te home hit h))
    | some x => exact ⟨x,rfl⟩

/-- The shared dispatch changes only administrative fields at unit,
substitution, mark and restore boundaries. -/
theorem passive : Passive (policy j sp) := by
  intro f same s x t run
  cases run
  obtain ⟨ty,want,_⟩ := same s
  simp [ordinaryPair,ordinaryType,ordinaryWant,ty,want]

/-- Use the shared dispatch when local checks preserve the source
invariant. This also handles both queue pops with the same policy. -/
theorem shared {g m} {w : History g m st} (p : Phases w)
    {a : Address} (plain : a.owner = none)
    (sig : Registry.SignatureSupport (quiet a) st)
    (bodies : Registry.RegisteredBodySupport (quiet a) st)
    (apart : Registry.DirectWritesApart (quiet a) w)
    (setup : AtRegistration (quiet a) w.source st → Active (quiet a) p.declared ∧
      CommittedInterval (policy a.unit a.span) w.source p.declared)
    (model : Carries (policy a.unit a.span) (Active (quiet a)) p.defined p.lowered)
    (owners : Named (policy a.unit a.span) a)
    (blocks : Blocks (policy a.unit a.span) a) :
    ordinaryPair a.unit a.span p.drained = ordinaryPair a.unit a.span w.source := by
  apply keep
  exact ordinarySchedule (p := p) (k := quiet a) plain (Entries.ofRegistry sig) bodies apart
    (fun reg => ⟨setup reg,fun b _ ms _ => passive.pop b ms,model⟩)
    (RecordingFrame.visits passive owners blocks)

/-- Replay a successful named lookup after intervening checker work.
The earlier evaluation fills its own key if the name is an alias.
No equality of the two cache tables is required. -/
theorem ownerReplay {s t : St} {name : Ident} {x y : Check.Ty}
    (prior : (Check.namedType name).run b = .ok (x,s))
    (later : Pass.Tables s t) (unit : t.cur = b.cur)
    (run : (Check.namedType name).run t = .ok (y,z)) : z = t := by
  unfold Check.namedType at prior run
  rw [show checkDepth = (checkDepth - 2) + 1 + 1 from rfl,Check.namedTypeAt.eq_def] at prior run
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at prior run
  obtain ⟨effect,_,_,cached⟩ := Pass.aliasRun (Pass.step (checkDepth - 2)).bareAliasStepAt
    (Pass.step (checkDepth - 2)).tyAt prior
  have tables := (effect.tables rfl).trans later
  apply ownerRead (n := checkDepth - 2) (name := name) _ run
  intro te home hit
  rw [tables.names,tables.units,unit] at hit
  rw [tables.units,unit]
  exact ⟨x,later.cache _ _ (cached _ _ hit)⟩

section
variable {pol : Policy} {k : Focus} {α : Type}

private theorem walkItems {xs : List α} {step : α → PUnit → M (ForInStep PUnit)}
    (run : (forIn xs PUnit.unit step).run b = .ok (PUnit.unit,z))
    (each : ∀ x ∈ xs, Walks pol k (step x PUnit.unit)) :
    Carries pol (Active k) b z := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil] at run; cases run; exact .refl _
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,t,head,tail⟩ := bindRun run
    have first := each x (.head _) head
    cases r with
    | done => cases tail; exact first
    | yield => exact first.trans (ih tail (fun y mem => each y (.tail _ mem)))

/-- Specs are registered at their file unit. The pass can install
a new source for model lowering but cannot change a recording. -/
theorem specs (ok : Passive pol) : Walks pol k Check.declareSpecs := by
  intro b x z run
  unfold Check.declareSpecs at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,units,last⟩ := bindRun run
  cases last
  apply walkItems units
  intro u _ s y t step active
  rw [StateT.run_bind,StateT.run_get,pure_bind] at step
  obtain ⟨⟨⟩,_,items,last⟩ := bindRun step
  cases last
  refine walkItems items ?_ active
  intro item mem v x w run pre
  have source := active.sources.files u item mem
  cases item <;> try solve | cases run; exact ⟨pre,.empty⟩
  case spec d =>
    have good : Good (quiet k.key u) d := source
    dsimp only at run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · contradiction
    · cases run
      let update := fun (a : St) =>
        {a with specs := a.specs.insert (s.units[u]!.pre ++ d.name.text) (d,u)}
      refine ⟨⟨?_,pre.mode⟩,ok.change update (fun _ => ⟨rfl,rfl,rfl⟩) v⟩
      have h := pre.sources
      exact ⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,
        Good.insert h.specs (Good.putSpec (u := u) good),h.calls,h.files,h.used⟩

private theorem walkUnit {u : Nat} {work : M α} (ok : Passive pol)
    (inside : Walks pol (⟨k.key,{k.mode with cur := u}⟩ : Focus) work) :
    Walks pol k (Check.inUnit u work) := by
  intro s x t run pre
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect run
  have entry : Mode.ofState {s with cur := u} = {k.mode with cur := u} := by
    rw [← pre.mode]; rfl
  obtain ⟨after,mid⟩ := inside body ⟨pre.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,entry⟩
  refine ⟨⟨after.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
    .seq (ok.change (fun a => {a with cur := u}) (fun _ => ⟨rfl,rfl,rfl⟩) s)
      (.seq mid (ok.change (fun a => {a with cur := s.cur}) (fun _ => ⟨rfl,rfl,rfl⟩) z))⟩
  change {Mode.ofState z with cur := s.cur} = k.mode
  rw [after.mode,← pre.mode]; rfl

/-- Registering derived fields reads callable signatures and extends
only the derived-field list. It never enters the method body. -/
theorem derived (ok : Passive pol) : Walks pol k Check.declareDerived := by
  intro b x z run
  unfold Check.declareDerived at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,units,last⟩ := bindRun run
  cases last
  apply walkItems units
  intro u _ s y t step
  obtain ⟨⟨⟩,_,inner,last⟩ := bindRun step
  cases last
  refine walkUnit ok ?_ inner
  intro a x c body
  obtain ⟨_,_,unit,rest⟩ := bindRun body
  cases unit
  obtain ⟨⟨⟩,_,items,last⟩ := bindRun rest
  cases last
  apply walkItems items
  intro item _ r y t call
  cases item <;> try solve | cases call; exact .refl _
  case struct d _ =>
    dsimp only at call
    split at call
    · cases call; exact .refl _
    obtain ⟨_,_,get,read⟩ := bindRun call
    cases get
    obtain ⟨_,_,key,check⟩ := bindRun read
    cases key
    split at check
    · obtain ⟨⟨⟩,_,fields,last⟩ := bindRun check
      cases last
      apply walkItems fields
      intro f _ p x q field h
      split at field
      · contradiction
      obtain ⟨_,_,read,tail⟩ := bindRun field
      rw [Pass.keyRun p (some d.name,none,f)] at read
      cases read
      obtain ⟨_,_,get,put⟩ := bindRun tail
      cases get
      split at put
      · obtain ⟨_,_,write,last⟩ := bindRun put
        cases last
        refine ⟨?_,.checked write (by apply ok; exact fun _ => ⟨rfl,rfl,rfl⟩)⟩
        cases write
        exact ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩
      · contradiction
    · cases check; exact .refl _

end

section
open BodyHistory.Pass (Tables Env)

/-- An actual owner read during registration, with the following table evolution. -/
private def PriorOwner (s : St) (slot : Pass.Slot) : Prop :=
  ∀ name, slot.2.1 = some name → Pass.formulaClass slot.2.2.2 = none →
    ∃ (a t : St) (x : Check.Ty), a.cur = slot.1 ∧ (Check.namedType name).run a = .ok (x,t) ∧ Tables t s

/-- A receiver-only function registered on a nominal type has that
type as its only parameter, under the header's actual lookup key. -/
private def Receiver (s : St) (slot : Pass.Slot) : Prop :=
  let f := slot.2.2.2
  s.callableOrder.Nodup → ∀ name id, slot.2.1 = some name →
    s.names.get? (s.units[slot.1]!.pre ++ name.text) = some (.def_ id) →
    f.kind = .fn → f.selfParam.isSome = true → f.params = [] →
    ∃ ret, s.callables.get? (Pass.key s slot.1 slot.2) = some (.fn [.def_ id] ret)

private theorem Receiver.later {h : Pass.Slot} (read : Receiver b h)
    (env : Env b z) (calls : Pass.CallFrame b z) : Receiver z h := by
  intro nd name id owner hit kind self empty
  rw [env.names,env.units] at hit
  obtain ⟨ret,sig⟩ := read (calls.order.sublist.nodup nd) name id owner hit kind self empty
  rw [env.keyEq]
  exact ⟨ret,calls.read nd sig⟩

private structure Registered (s t : St) (slots : List Pass.Slot) : Prop where
  env : Env s t
  cur : t.cur = s.cur
  tables : Tables s t
  calls : Pass.CallFrame s t
  prior : ∀ h ∈ slots, PriorOwner t h
  receiver : ∀ h ∈ slots, Receiver t h

private theorem priorLater {h : Pass.Slot} (read : PriorOwner b h) (later : Tables b z) :
    PriorOwner z h := by
  intro name eq cls
  obtain ⟨a,t,x,u,run,post⟩ := read name eq cls
  exact ⟨a,t,x,u,run,post.trans later⟩

private theorem registrationLoop {α : Type} {xs : List α}
    {step : α → PUnit → M (ForInStep PUnit)} (rows : St → α → List Pass.Slot)
    (fixed : ∀ {s t}, Env s t → t.cur = s.cur → ∀ x, rows t x = rows s x)
    (run : (forIn xs PUnit.unit step).run b = .ok (PUnit.unit,z))
    (one : ∀ x s t r, (step x PUnit.unit).run s = .ok (r,t) →
      r = .yield PUnit.unit ∧ Registered s t (rows s x)) :
    Registered b z (xs.flatMap (rows b)) := by
  induction xs generalizing b with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨.refl _,rfl,.refl _,.same rfl rfl,by simp,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,m,a,rest⟩ := bindRun run
    obtain ⟨rfl,head⟩ := one x b m r a
    have tail := ih rest
    rw [funext (fixed head.env head.cur)] at tail
    refine ⟨head.env.trans tail.env,tail.cur.trans head.cur,head.tables.trans tail.tables,
      head.calls.trans tail.calls,?_,?_⟩
    · intro slot mem
      exact (List.mem_append.mp mem).elim
        (fun pos => priorLater (head.prior _ pos) tail.tables) (tail.prior _)
    · intro slot mem
      exact (List.mem_append.mp mem).elim
        (fun pos => (head.receiver _ pos).later tail.env tail.calls) (tail.receiver _)

private theorem prepStep {f : M Bool} (safe : Pass.Safe f) (s : St) :
    Lexical.Keeps (fun t => Env s t ∧ t.cur = s.cur ∧ Tables s t ∧ Pass.CallFrame s t) f := by
  intro t pre v y run
  have h := safe.progress (b := true) run
  exact ⟨pre.1.trans h.toEffect.env,h.cur.trans pre.2.1,pre.2.2.1.trans (h.tables rfl),
    pre.2.2.2.trans h.toEffect.calls⟩

private theorem pick {α : Type} {p : Prop} [Decidable p] {left right : M α} {r}
    (run : (if p then left else right).run b = .ok (r,z)) :
    (p ∧ left.run b = .ok (r,z)) ∨ (¬p ∧ right.run b = .ok (r,z)) := by
  split at run <;> simp_all

/- The checker continuation after choosing the key. The registration proof
uses definitional equality with the successful checker loop below. -/
open Check (err namedType withSelfTy ty structFields) in
private def commitHeader (u : Nat) (owner : Option Ident) (f : FnItem) (k : String)
    (formula : Option Bool) : M (ForInStep PUnit) := do
  modify fun s => { s with fnDefs := s.fnDefs.insert k (f,u) }
  if let some fair := formula then
    if f.kind == .action || f.selfParam.isSome || !f.params.isEmpty then
      err f.name.span s!"{f.name.text} returns a formula, so it is a `fn` without parameters"
    let cur := (← get).cur
    modify fun s => { s with callables := s.callables.insert k (.formula f fair cur) }
    return .yield ()
  let ownerTy ← owner.mapM namedType
  let mut params : List Check.Ty := []
  if let some sp := f.selfParam then
    let some o := ownerTy | err sp.span "`self` is a parameter of a method, in an `impl`"
    params := [o]
  for p in f.params do
    let .mk _ pt _ := p
    params := params ++ [← withSelfTy ownerTy (ty pt)]
  let ret ← withSelfTy ownerTy (ty f.ret)
  match f.kind with
  | .fn => modify fun s => { s with callables := s.callables.insert k (.fn params ret) }
  | .action =>
    let state := match ret with | .tuple [a, _] => a | t => t
    let read := f.selfParam.any (·.mode == .borrow)
    if !read && !(← get).plainReturns.contains k && (← structFields state).isNone then
      err f.ret.sp s!"action {f.name.text} must return a state, a struct, or a state and a result: `-> (S, T)`"
    modify fun s => { s with callables := s.callables.insert k (.action params ret) }
  return .yield ()

/-- The duplicate check precedes parameter and result checks. Even
if those checks add pending methods, this write leaves every entry
present at the duplicate check intact. -/
private theorem freshCall {s y t : St} {k : String} {value : Check.Callable}
    (fresh : s.callables.get? k = none) (prior : Pass.CallFrame s y)
    (order : t.callableOrder = y.callableOrder)
    (put : t.callables = y.callables.insert k value) : Pass.CallFrame s t := by
  refine ⟨by rw [order]; exact prior.order,?_⟩
  intro nd key c hit
  have apart : k ≠ key := by rintro rfl; rw [fresh] at hit; contradiction
  rw [put,Std.HashMap.get?_insert,ite_eq_right (by simpa using apart)]
  exact prior.read (by rwa [← order]) hit

private theorem committedReceiver {s t : St} {u o i f k formula r}
    (key : Pass.key s s.cur (o,i,f) = k)
    (run : (commitHeader u o f k formula).run s = .ok (r,t))
    (env : Env s t) : Receiver t (s.cur,o,i,f) := by
  intro _ name id named hit kind self empty
  change o = some name at named
  change f.kind = .fn at kind
  change f.selfParam.isSome = true at self
  change f.params = [] at empty
  subst o
  rw [env.names,env.units] at hit
  dsimp only at hit ⊢
  rw [env.keyEq,key]
  unfold commitHeader at run
  obtain ⟨⟨⟩,m,put,work⟩ := bindRun run
  have lookup : (Check.namedType name).run m = .ok (.def_ id,m) := by
    cases put
    exact namedReceiver hit
  cases formula with
  | some =>
    rcases pick work with ⟨_,bad⟩ | ⟨off,_⟩
    · contradiction
    · simp [self] at off
  | none =>
    obtain ⟨owner,x,read,rest⟩ := bindRun work
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,value,done⟩ := bindRun read
    rw [lookup] at value
    cases value; cases done
    obtain ⟨sp,has⟩ := Option.isSome_iff_exists.mp self
    simp only [has,empty,List.forIn_nil,kind] at rest
    obtain ⟨_,_,args,ret⟩ := bindRun rest
    cases args
    obtain ⟨rt,_,_,write⟩ := bindRun ret
    cases write
    exact ⟨rt,by simp⟩

private theorem regStep {s t : St} {u o i f k formula r}
    (key : Pass.key s s.cur (o,i,f) = k)
    (fresh : s.callables.get? k = none) (eq : Pass.formulaClass f = formula)
    (run : (commitHeader u o f k formula).run s = .ok (r,t)) :
    r = .yield PUnit.unit ∧ Registered s t [(s.cur,o,i,f)] := by
  have receiver := committedReceiver key run
  unfold commitHeader at run
  obtain ⟨⟨⟩,m,put,work⟩ := bindRun run
  have em : Env s m := by cases put; exact ⟨rfl,rfl,rfl⟩
  have tm : Tables s m := by cases put; exact .same rfl rfl rfl rfl rfl rfl rfl
  have cm : m.cur = s.cur := by cases put; rfl
  have calls : Pass.CallFrame s m := by cases put; exact .same rfl rfl
  clear run put
  cases formula with
  | some =>
    rcases pick work with ⟨_,bad⟩ | ⟨_,good⟩
    · contradiction
    cases good
    refine ⟨rfl,em.trans ⟨rfl,rfl,rfl⟩,cm,tm.trans (.same rfl rfl rfl rfl rfl rfl rfl),
      freshCall fresh calls rfl rfl,?_,by
        intro h mem; cases List.mem_singleton.mp mem; exact receiver (em.trans ⟨rfl,rfl,rfl⟩)⟩
    intro h mem
    cases List.mem_singleton.mp mem
    intro name yes cls
    change Pass.formulaClass f = none at cls
    rw [cls] at eq
    contradiction
  | none =>
    obtain ⟨owner,x,own,rest⟩ := bindRun work
    have eff : Pass.Progress true m x := by
      refine Pass.Safe.progress ?_ own
      checker_effect
    have read : PriorOwner x (s.cur,o,i,f) := by
      intro name named _
      change o = some name at named
      subst o
      rw [Option.mapM_some,← bind_pure_comp] at own
      obtain ⟨ty,_,run,done⟩ := bindRun own
      cases done
      exact ⟨m,x,ty,cm,run,.refl _⟩
    suffices r = .yield PUnit.unit ∧ Env x t ∧ t.cur = x.cur ∧ Tables x t ∧ Pass.CallFrame s t by
      obtain ⟨out,env,cur,tables,frame⟩ := this
      refine ⟨out,em.trans (eff.toEffect.env.trans env),cur.trans (eff.cur.trans cm),
        tm.trans ((eff.tables rfl).trans tables),frame,?_,by
          intro h mem; cases List.mem_singleton.mp mem
          exact receiver (em.trans (eff.toEffect.env.trans env))⟩
      intro h mem
      cases List.mem_singleton.mp mem
      exact priorLater read tables
    have before := calls.trans eff.toEffect.calls
    clear own work
    have types : ∀ o pt, Pass.Safe (Check.withSelfTy o (Check.ty pt)) := by
      intros; checker_effect
    cases self : f.selfParam <;> simp only [self] at rest
    case' some sp =>
      cases owner
      case none => contradiction
    all_goals
      obtain ⟨ps,y,par,ret⟩ := bindRun rest
      have hp : Pass.Progress true x y := by
        first | exact (Pass.params (xs := f.params) (init := []) (types _) par).1
              | exact (Pass.params (xs := f.params) (init := [_]) (types _) par).1
      obtain ⟨rt,w,rtRun,write⟩ := bindRun ret
      have pre := hp.trans ((types _ _).progress rtRun)
      cases kind : f.kind <;> simp only [kind] at write
      case fn =>
        cases write
        exact ⟨rfl,pre.toEffect.env.trans ⟨rfl,rfl,rfl⟩,pre.cur,
          (pre.tables rfl).trans (.same rfl rfl rfl rfl rfl rfl rfl),
          freshCall fresh (before.trans pre.toEffect.calls) rfl rfl⟩
      case action =>
        rw [StateT.run_bind,StateT.run_get,pure_bind] at write
        obtain ⟨fields,last,query,check⟩ := bindRun write
        rcases pick check with ⟨_,bad⟩ | ⟨_,done⟩
        · contradiction
        cases done
        have final := pre.trans ((Pass.Safe.structFields _).progress query)
        exact ⟨rfl,final.toEffect.env.trans ⟨rfl,rfl,rfl⟩,final.cur,
          (final.tables rfl).trans (.same rfl rfl rfl rfl rfl rfl rfl),
          freshCall fresh (before.trans final.toEffect.calls) rfl rfl⟩

open Check (builtinHead monoImpl q) in
private def prepareLoop (j : Nat) (xs : List Item) : M (Std.HashMap (String × String) TypeExpr) :=
  forIn xs ({} : Std.HashMap (String × String) TypeExpr)
    fun item declaredReturns => do
      let mut declaredReturns := declaredReturns
      if let .trait t := item then
        if j == 0 && t.keyword == .trait && t.typeParams.isEmpty then
          for method in t.items do
            declaredReturns := declaredReturns.insert (t.name.text, method.name.text) method.ret
      let .impl i := item | return .yield declaredReturns
      if ← builtinHead i then
        modify fun s => { s with builtinImpls := s.builtinImpls ++ [(j, i)] }
      else if i.traitPath.isNone && (← monoImpl i) then
        let key ← q i.ty.text
        modify fun s => { s with genericImpls := s.genericImpls.insert key ((s.genericImpls.getD key []) ++ [(j, i)]) }
      return .yield declaredReturns

open Check (err callableKey Opaque) in
private def headerLoop (j : Nat) (declaredReturns : Std.HashMap (String × String) TypeExpr)
    (hs : List Header) : M PUnit :=
  forIn hs PUnit.unit fun (owner, iface, f) _ => do
    unless f.typeParams.isEmpty do err f.name.span "unsupported generic function"
    let key ← callableKey owner f iface
    if (← get).callables.contains key then err f.name.span s!"{key} is defined twice"
    if let some ⟨[i], _⟩ := iface then
      if let some declared := declaredReturns.get? (i.text, f.name.text) then
        let result := if f.kind == .fn then f.ret else declared
        match Opaque.ofType result (.iface i.text) with
        | .none => pure ()
        | shape => modify fun s => { s with plainReturns := s.plainReturns.insert key shape }
    commitHeader j owner f key (Pass.formulaClass f)

private def registerUnit (j : Nat) (_ : PUnit) : M (ForInStep PUnit) := do
  Check.inUnit j do
    let returns ← prepareLoop j (← Check.unit).file.items
    let _ ← headerLoop j returns (← Check.fnItems)
    pure ()
  return .yield ()

/-- The two loops split at the checker's actual read of fnItems. -/
private theorem registrationRun (run : Check.declareCallables.run b = .ok ((),z)) :
    (forIn (List.range b.units.size) PUnit.unit registerUnit).run b = .ok (PUnit.unit,z) := by
  unfold Check.declareCallables at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  exact loop

private theorem prepared {j xs returns} (run : (prepareLoop j xs).run b = .ok (returns,z)) :
    Env b z ∧ z.cur = b.cur ∧ Tables b z ∧ Pass.CallFrame b z := by
  unfold prepareLoop at run
  refine (show Lexical.Keeps (fun t => Env b t ∧ t.cur = b.cur ∧ Tables b t ∧ Pass.CallFrame b t) _
    from ?_) (s := b) ⟨.refl _,rfl,.refl _,.same rfl rfl⟩ run
  apply Lexical.loop
  intro item acc
  cases item <;> dsimp only <;> try exact Lexical.ret
  case trait =>
    split
    · apply Lexical.seq
      · apply Lexical.loop; intros; exact Lexical.ret
      · intros; exact Lexical.ret
    · exact Lexical.ret
  case impl i =>
    apply Lexical.seq (prepStep (Pass.Safe.builtinHead _) _)
    intro builtin
    split
    · intro s pre v t run
      cases run
      exact ⟨pre.1.trans ⟨rfl,rfl,rfl⟩,pre.2.1,pre.2.2.1.trans (.same rfl rfl rfl rfl rfl rfl rfl),
        pre.2.2.2.trans (.same rfl rfl)⟩
    · apply Lexical.seq (prepStep (Pass.Safe.monoImpl _) _)
      intro mono
      split
      · intro s pre v t run
        obtain ⟨_,_,read,put⟩ := bindRun run
        cases read; cases put
        exact ⟨pre.1.trans ⟨rfl,rfl,rfl⟩,pre.2.1,pre.2.2.1.trans (.same rfl rfl rfl rfl rfl rfl rfl),
          pre.2.2.2.trans (.same rfl rfl)⟩
      · exact Lexical.ret

/-- Both the table history and the recording proof use these same
intermediate states, including the unit restored at the end. -/
private theorem unitRuns {s t : St} {r} (run : (registerUnit j PUnit.unit).run s = .ok (r,t)) :
    ∃ returns, ∃ y c : St, r = .yield PUnit.unit ∧ t = {c with cur := s.cur} ∧
      (prepareLoop j s.units[j]!.file.items).run {s with cur := j} = .ok (returns,y) ∧
      (headerLoop j returns (Pass.items y y.cur)).run y = .ok (PUnit.unit,c) := by
  unfold registerUnit at run
  obtain ⟨⟨⟩,_,inside,done⟩ := bindRun run
  cases done
  obtain ⟨c,body,rfl⟩ := Pass.inUnitEffect inside
  obtain ⟨file,x,unit,rest⟩ := bindRun body
  obtain ⟨returns,y,prep,checking⟩ := bindRun rest
  cases unit
  rw [StateT.run_bind,Pass.itemsRun,okBind] at checking
  obtain ⟨⟨⟩,_,steps,last⟩ := bindRun checking
  cases last
  exact ⟨returns,y,c,rfl,rfl,prep,steps⟩

set_option maxHeartbeats 1600000 in
private theorem registeredUnit {u : Nat} {a t : St} {r}
    (ok : (registerUnit u PUnit.unit).run a = .ok (r,t)) :
    r = .yield PUnit.unit ∧ Registered a t ((Pass.items a u).map (u,·)) := by
  obtain ⟨returns,y,c,rfl,rfl,prep,steps⟩ := unitRuns ok
  clear ok
  let start := {a with cur := u}
  have before : Env start y ∧ y.cur = start.cur ∧ Tables start y ∧ Pass.CallFrame start y := prepared prep
  unfold headerLoop at steps
  have stage : Registered y c ((Pass.items y y.cur).flatMap (fun h => [(y.cur,h)])) := by
    refine registrationLoop (fun s h => [(s.cur,h)]) (fun _ cur _ => by rw [cur]) steps ?_
    rintro ⟨o,i,f⟩ a b r each
    clear prep steps
    clear before start
    rcases pick each with ⟨_,chosen⟩ | ⟨_,bad⟩
    case inr => contradiction
    obtain ⟨_,_,query,rest⟩ := bindRun chosen
    rw [Pass.keyRun a (o,i,f)] at query
    cases query
    obtain ⟨_,_,read,check⟩ := bindRun rest
    cases read
    rcases pick check with ⟨_,bad⟩ | ⟨absent,record⟩
    · contradiction
    have fresh := Pass.absent absent
    clear each rest chosen check
    dsimp only at record
    split at record
    · split at record
      · split at record
        · exact regStep (formula := Pass.formulaClass f) rfl fresh rfl record
        · obtain ⟨⟨⟩,m,plain,work⟩ := bindRun record
          have env : Env a m := by cases plain; exact ⟨rfl,rfl,rfl⟩
          have keep : Tables a m := by cases plain; exact .same rfl rfl rfl rfl rfl rfl rfl
          have cur : m.cur = a.cur := by cases plain; rfl
          rw [← cur]
          suffices r = .yield PUnit.unit ∧ Registered m b _ by
            exact ⟨this.1,env.trans this.2.env,this.2.cur.trans cur,
              keep.trans this.2.tables,
              (show Pass.CallFrame a m by cases plain; exact .same rfl rfl).trans this.2.calls,
              this.2.prior,this.2.receiver⟩
          exact regStep (formula := Pass.formulaClass f) (by rw [env.keyEq,cur])
            (by cases plain; exact fresh) rfl work
      · exact regStep (formula := Pass.formulaClass f) rfl fresh rfl record
    · exact regStep (formula := Pass.formulaClass f) rfl fresh rfl record
  have env := before.1.trans stage.env
  have tables := before.2.2.1.trans stage.tables
  refine ⟨rfl,⟨env.input,env.names,env.generic⟩,rfl,?_,?_,?_,?_⟩
  · exact ⟨tables.units,tables.names,tables.generic,tables.globals,tables.size,tables.rows,tables.origin,tables.cache⟩
  · have frame := before.2.2.2.trans stage.calls
    exact ⟨frame.order,frame.read⟩
  · intro slot pos
    obtain ⟨h,mem,rfl⟩ := List.mem_map.mp pos
    have hit : h ∈ Pass.items y y.cur := by rw [before.2.1,before.1.itemsEq]; exact mem
    have he := stage.prior (y.cur,h) (List.mem_flatMap.mpr ⟨h,hit,.head _⟩)
    rw [before.2.1] at he
    exact priorLater he (.same rfl rfl rfl rfl rfl rfl rfl)
  · intro slot pos
    obtain ⟨h,mem,rfl⟩ := List.mem_map.mp pos
    have hit : h ∈ Pass.items y y.cur := by rw [before.2.1,before.1.itemsEq]; exact mem
    have he := stage.receiver (y.cur,h) (List.mem_flatMap.mpr ⟨h,hit,.head _⟩)
    rw [before.2.1] at he
    exact he.later ⟨rfl,rfl,rfl⟩ (.same rfl rfl)

private theorem registered (run : Check.declareCallables.run b = .ok ((),z)) :
    Registered b z (Pass.slots b (List.range b.units.size)) := by
  exact registrationLoop (fun s u => (Pass.items s u).map (u,·))
    (fun env _ u => by rw [env.itemsEq]) (registrationRun run) (fun _ _ _ _ => registeredUnit)

/-- Ordinary header insertion and the type checks interleaved with
it preserve earlier callables under the selected log condition. -/
theorem registrationCalls (run : Check.declareCallables.run b = .ok ((),z)) :
    Pass.CallFrame b z := (registered run).calls

/-- Read a nominal receiver-only signature after all ordinary units
have been registered, including the checks of subsequent headers. -/
theorem registeredReceiver {u name i f id}
    (run : Check.declareCallables.run b = .ok ((),z))
    (unique : z.callableOrder.Nodup) (valid : Pass.Valid z (u,some name,i,f))
    (hit : z.names.get? (z.units[u]!.pre ++ name.text) = some (.def_ id))
    (kind : f.kind = .fn) (self : f.selfParam.isSome = true) (empty : f.params = []) :
    ∃ ret, z.callables.get? (Pass.key z u (some name,i,f)) = some (.fn [.def_ id] ret) := by
  have saved := registered run
  have mem := saved.env.valid.mp valid
  exact saved.receiver (u,some name,i,f)
    (List.mem_flatMap.mpr ⟨u,mem.1,List.mem_map.mpr ⟨_,mem.2,rfl⟩⟩)
    unique name id rfl hit kind self empty

variable {g : Graph} {model : String} {w : History g model st} {v : Visit}

private theorem earlier (p : Phases w) {slot : Pass.Slot}
    (mem : slot ∈ Pass.slots p.declared (List.range p.declared.units.size)) :
    PriorOwner p.declared slot := by
  have setup := p.setup
  unfold declarations at setup
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun setup
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,_,h⟩ := bindRun h
  obtain ⟨⟨⟩,b,calls,h⟩ := bindRun h
  obtain ⟨_,_,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,last⟩ := bindRun h
  have post : Pass.Progress true b p.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress last)
  have saved := registered calls
  have env := saved.env.trans post.toEffect.env
  rw [env.units,env.slotsEq] at mem
  exact priorLater (saved.prior slot mem) (post.tables rfl)

private theorem ownerUnchanged (p : Phases w) (uniq : Pass.Unique st) (hv : v ∈ w.visits)
    {key sig o y} (hit : lookup v = .ok (key,some sig,v.job.localState v.before))
    (run : v.job.owner.run (v.job.localState v.before) = .ok (o,y)) :
    y = v.job.localState v.before := by
  have done := w.completed v hv
  rw [p.visits,List.append_assoc] at hv
  rcases List.mem_append.mp hv with direct | queued
  · have jobs := Pass.direct p.calls
    have empty : Account w.source [] := by
      rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact Pass.emptyStart _
    have after := (Pass.logs p).1.unique uniq
    have book := (Pass.setupRun p.setup).2.2.2.2 empty (jobs.effect.toEffect.trail.unique after)
    have pos := List.mem_map_of_mem (f := Visit.job) direct
    rw [jobs.jobs] at pos
    obtain ⟨⟨u,opt,i,f⟩,hj,job⟩ := List.mem_map.mp pos
    have prior := (((Pass.Safe.job _).run done).trans (jobs.steps _ direct).2.toEffect).trail.unique after
    have pre := (jobs.steps _ direct).1.toEffect
    have read := Pass.ordinaryLookup pre prior (book.listed _ hj).1 job.symm
    rw [read] at hit
    have regular := book.regular _ hj sig (by exact congrArg (fun x => x.2.1) (Except.ok.inj hit))
    rw [← job] at run ⊢
    cases opt with
    | none => cases run; rfl
    | some name =>
      obtain ⟨a,t,x,cur,old,tables⟩ := earlier p hj name rfl regular
      rw [Job.owner,Option.mapM_some,← bind_pure_comp] at run
      obtain ⟨ty,mid,again,last⟩ := bindRun run
      cases last
      exact ownerReplay old ((tables.trans ((jobs.steps _ direct).1.tables rfl)).trans
        (.same rfl rfl rfl rfl rfl rfl rfl)) cur.symm again
  · have gen := ((queueOrder p).methods v queued).1
    obtain ⟨job,b,t⟩ := v
    cases job with
    | ordinary => contradiction
    | instanceOf => cases run; rfl

/-- Registration already resolved each ordinary receiver at its declaring unit.
Queued instances carry their owner. Only the marked block remains to frame. -/
theorem jobInterval (p : Phases w) (uniq : Pass.Unique st) (hv : v ∈ w.visits)
    (block : ∀ q, blockAt v = some q → ∀ {t},
      (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      CommittedInterval (policy j sp) q.start t) :
    CommittedInterval (policy j sp) v.before v.after := by
  apply visit (w.completed v hv) _ block
  intro key sig o y hit run
  rw [ownerUnchanged p uniq hv hit run]
  exact .empty

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Lexical (Keeps)
variable {base : St}

open Lean Elab Tactic in
elab "ordinary_unchanged" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``policy).getPrefix ++ `Unchanged) (fun goal => goal.assumption) g
  replaceMainGoal []

local notation "Unwritten" => Keeps (fun t => ordinaryPair j sp t = ordinaryPair j sp base)

theorem Unchanged.inUnit {α : Type} {unit : Nat} {f : M α}
    (work : Unwritten f) : Unwritten (Check.inUnit unit f) := by
  unfold Check.inUnit
  ordinary_unchanged

theorem Unchanged.unit : Unwritten (Check.unit) := by
  unfold Check.unit
  ordinary_unchanged

theorem Unchanged.q a : Unwritten (Check.q a) := by
  unfold Check.q
  ordinary_unchanged

theorem Unchanged.scopedPath a : Unwritten (Check.scopedPath a) := by
  unfold Check.scopedPath
  ordinary_unchanged

theorem Unchanged.qualify a : Unwritten (Check.qualify a) := by
  unfold Check.qualify
  ordinary_unchanged

theorem Unchanged.modelHasInductive : Unwritten (Check.modelHasInductive) := by
  unfold Check.modelHasInductive
  ordinary_unchanged

theorem Unchanged.declareTypeName a b : Unwritten (Check.declareTypeName a b) := by
  unfold Check.declareTypeName
  ordinary_unchanged

theorem Unchanged.pushType a : Unwritten (Check.pushType a) := by
  unfold Check.pushType
  ordinary_unchanged

theorem Unchanged.givenType a : Unwritten (Check.givenType a) := by
  unfold Check.givenType
  ordinary_unchanged

theorem Unchanged.givenConst a : Unwritten (Check.givenConst a) := by
  unfold Check.givenConst
  ordinary_unchanged

theorem Unchanged.declareGeneric a b : Unwritten (Check.declareGeneric a b) := by
  unfold Check.declareGeneric
  ordinary_unchanged

theorem Unchanged.declareTypes : Unwritten (Check.declareTypes) := by
  unfold Check.declareTypes
  ordinary_unchanged

theorem Unchanged.declareConsts a : Unwritten (Check.declareConsts a) := by
  unfold Check.declareConsts
  ordinary_unchanged

theorem Unchanged.checkGivens : Unwritten (Check.checkGivens) := by
  unfold Check.checkGivens
  ordinary_unchanged

theorem Unchanged.callableKey a f i : Unwritten (Check.callableKey a f i) := by
  unfold Check.callableKey
  ordinary_unchanged

theorem Unchanged.declareDerived : Unwritten Check.declareDerived := by
  unfold Check.declareDerived
  ordinary_unchanged

theorem Unchanged.declareSpecs : Unwritten Check.declareSpecs := by
  unfold Check.declareSpecs
  ordinary_unchanged

private theorem unchanged {α : Type} {f : M α} (h : ∀ base,
    Keeps (fun t => ordinaryPair j sp t = ordinaryPair j sp base) f) {x : α}
    (run : f.run b = .ok (x,z)) : CommittedInterval (policy j sp) b z :=
  .checked run (fun _ _ same => h b rfl same)

/-- The prefix through the check of supplied bindings is entirely
administrative. The type definition pass can evaluate bounds. -/
theorem registrationStart (run : registrationInput.run b = .ok ((),z)) :
    ∃ a t s, Check.declareTypes.run b = .ok ((),a) ∧
      (Check.declareConsts false).run a = .ok ((),t) ∧ Check.checkGivens.run t = .ok ((),s) ∧
      CommittedInterval (policy j sp) b s ∧ Check.defineTypes.run s = .ok ((),z) := by
  unfold registrationInput at run
  obtain ⟨⟨⟩,_,types,h⟩ := bindRun run
  obtain ⟨⟨⟩,_,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,givens,body⟩ := bindRun h
  refine ⟨_,_,_,types,consts,givens,?_,body⟩
  exact .seq (unchanged (fun _ => Unchanged.declareTypes) types)
    (.seq (unchanged (fun _ => Unchanged.declareConsts false) consts)
      (unchanged (fun _ => Unchanged.checkGivens) givens))

private theorem afterRegistration {g m} {w : History g m st} (p : Phases w) {r h : St}
    (pre : registrationInput.run w.source = .ok ((),r))
    (reg : Check.declareCallables.run r = .ok ((),h)) :
    ∃ u v, Check.declareDerived.run h = .ok ((),u) ∧
      Check.declareSpecs.run u = .ok ((),v) ∧ Check.defineConsts.run v = .ok ([],p.declared) := by
  have run := p.setup
  have phasesEq : declarations = (do
      registrationInput
      Check.declareCallables
      Check.declareDerived
      Check.declareSpecs
      Check.defineConsts) := by simp only [declarations,registrationInput,bind_assoc]
  rw [phasesEq,StateT.run_bind,pre,okBind,StateT.run_bind,reg,okBind] at run
  obtain ⟨⟨⟩,_,fields,tail⟩ := bindRun run
  obtain ⟨⟨⟩,_,spec,last⟩ := bindRun tail
  exact ⟨_,_,fields,spec,last⟩

/-- Cut setup at the actual three checks that can evaluate source
expressions. Both intervening declaration intervals preserve the
ordinary pair without requiring support for unregistered bodies. -/
theorem setup {g m} {w : History g m st} {k : Focus} (p : Phases w)
    (registration : AtRegistration k w.source st)
    (remaining : ∀ {a t s r h u v},
      Check.declareTypes.run w.source = .ok ((),a) →
      (Check.declareConsts false).run a = .ok ((),t) →
      Check.checkGivens.run t = .ok ((),s) →
      Check.defineTypes.run s = .ok ((),r) →
      Pass.Env r st → Headers k r → Check.declareCallables.run r = .ok ((),h) →
      Check.declareDerived.run h = .ok ((),u) → Check.declareSpecs.run u = .ok ((),v) →
      (∃ errors, Check.defineConsts.run v = .ok (errors,p.declared)) →
      CommittedInterval (policy j sp) s r ∧ CommittedInterval (policy j sp) r h ∧
      CommittedInterval (policy j sp) v p.declared) :
    CommittedInterval (policy j sp) w.source p.declared := by
  obtain ⟨r,h,pre,reg,env,headers⟩ := registration
  obtain ⟨_,_,fields,specs,last⟩ := afterRegistration p pre reg
  obtain ⟨_,_,_,types,consts,givens,first,defs⟩ := registrationStart (j := j) (sp := sp) pre
  obtain ⟨middle,calls,finish⟩ :=
    remaining types consts givens defs env headers reg fields specs ⟨_,last⟩
  exact first.seq (middle.seq (calls.seq
    ((unchanged (fun _ => Unchanged.declareDerived) fields).seq
      ((unchanged (fun _ => Unchanged.declareSpecs) specs).seq finish))))

end
section
variable {pol : Policy} {k : Focus} {α β : Type}

private theorem positions {xs : List α} {step : α → M β}
    (all : ∀ a ∈ xs, Walks pol k (step a)) : Walks pol k (xs.mapM step) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact Walks.pure _
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply Walks.bind (all a (.head _))
    intro _
    apply Walks.bind (ih (fun b mem => all b (.tail _ mem)))
    intro _
    exact Walks.pure _

private def fieldsAt (d : Nat) (decls : List FieldDecl) : M (List Check.Field) := do
  let mut out : List Check.Field := []
  for f in decls do
    if out.any (·.name == f.name.text) then Check.err f.name.span s!"field {f.name.text} is declared twice"
    out := out ++ [⟨f.name.text, ← Check.tyAt d f.ty⟩]
  return out

private theorem fieldTypes {fs : List FieldDecl} {d : Nat}
    (ty : ∀ t, Good k t → Walks pol k (Check.tyAt d t))
    (good : Good k fs) : Walks pol k (fieldsAt d fs) := by
  unfold fieldsAt
  apply Walks.bind
  · apply Walks.loop
    intro f mem fields
    dsimp only
    split
    · apply Walks.failure
    apply Walks.bind (ty f.ty (good f mem))
    intro _; exact Walks.pure _
  · intro _; exact Walks.pure _

private theorem kindUpdate (ok : Passive pol) (id : Nat) (kind : Check.DefKind) :
    Walks pol k (Check.setKind id kind) := by
  unfold Check.setKind
  exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
    (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)

set_option maxHeartbeats 1800000 in
/-- A type definition only evaluates the field and payload types of
a supported declaration, or resolves its own alias. -/
theorem defineTypes {r : Address} (ok : Passive pol)
    (ty : ∀ u (t : TypeExpr), Good (quiet r u) t → Walks pol (quiet r u) (Check.ty t))
    (named : Named pol r) : Walks pol (quiet r) Check.defineTypes := by
  unfold Check.defineTypes
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.loop
    intro u _ x
    apply Walks.bind
    · apply Walks.inUnit ok
      unfold Check.unit
      apply Walks.read
      intro b active
      have cur : b.cur = u := congrArg Mode.cur active.mode
      apply Walks.bind
      · apply Walks.loop
        intro item mem y
        have good := active.sources.files b.cur item mem
        rw [cur] at good
        cases item <;> try exact Walks.pure _
        case struct =>
          dsimp only
          apply Walks.read
          intro _ _
          unfold Check.q Check.unit
          apply Walks.read
          intro _ _
          split
          · apply Walks.bind (fieldTypes (d := checkDepth) (ty u) good.1)
            intro _
            apply Walks.bind (kindUpdate ok _ _)
            intro _
            split
            · apply Walks.bind
              · apply Walks.loop
                intro f _ _
                split
                · apply Walks.bind
                  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
                      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
                  · intro _; exact Walks.pure _
                · exact Walks.pure _
              · intro _; exact Walks.pure _
            · exact Walks.pure _
          · exact Walks.pure _
        case type d =>
          dsimp only
          split
          · exact Walks.pure _
          change Good (quiet r u) d.def_ at good
          cases h : d.def_ with
          | atoms => exact Walks.pure _
          | alias =>
            apply Walks.bind
            · intro s x t run input
              exact named input run
            intro _; exact Walks.pure _
          | variant ds =>
            rw [h] at good
            apply Walks.read
            intro _ _
            unfold Check.q Check.unit
            apply Walks.read
            intro _ _
            split
            · apply Walks.bind
              · apply Walks.loop
                intro entry pos _
                obtain ⟨ctor,i⟩ := entry
                have payload : Good (quiet r u) ctor.payload :=
                  good ctor (List.of_mem_zip pos).1
                dsimp only
                split
                · apply Walks.failure
                cases p : ctor.payload <;> rw [p] at payload <;> apply Walks.bind
                case none.a => exact Walks.pure _
                case named.a => exact fieldTypes (d := checkDepth) (ty u) payload
                case positional.a =>
                  apply positions
                  rintro ⟨t,j⟩ ht
                  apply Walks.bind (ty u t (payload t (List.of_mem_zip ht).1))
                  intro _; exact Walks.pure _
                all_goals
                  intro _
                  apply Walks.read
                  intro _ _
                  apply Walks.bind
                  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
                      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
                  · intro _; exact Walks.pure _
              intro _
              apply Walks.bind (kindUpdate ok _ _)
              intro _; exact Walks.pure _
            · exact Walks.pure _
      · intro _; exact Walks.pure _
    · intro _; exact Walks.pure _
  · intro _; exact Walks.pure _

end
section
variable {pol : Policy} {k : Focus} {α : Type} {f : M α}

/-- An alias body runs at its declaring unit with ordinary recording
even if its caller is a generated method. The successful run restores
the caller's mode and retains changes in the checked interval. -/
theorem declaration {unit sub} (ok : Passive pol)
    (inner : Walks pol (quiet k.key unit) f) :
    Walks pol k (Check.inDeclaration unit sub f) :=
  Walks.inDeclaration ok inner

private theorem scalarState {s z : St} {x name}
    (run : (Check.scalarType? name).run s = .ok (x,z)) : z = s := by
  simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at run
  split at run <;> cases run <;> rfl

private theorem bare {n : Nat} {t : TypeExpr} : Walks pol k (Check.bareAliasStepAt n t) := by
  intro s x z run
  suffices z = s by subst z; exact .refl _
  cases n with
  | zero => rw [Check.bareAliasStepAt] at run; contradiction
  | succ n =>
    rw [Check.bareAliasStepAt.eq_def] at run
    dsimp only at run
    split at run
    · obtain ⟨_,_,read,rest⟩ := bindRun run
      cases read
      split at rest
      · cases rest; rfl
      obtain ⟨_,_,get,rest⟩ := bindRun rest
      cases get
      split at rest
      · obtain ⟨_,_,q,last⟩ := bindRun rest
        cases last
        exact qualifyState q
      split at rest
      · cases rest; rfl
      obtain ⟨_,_,scalar,rest⟩ := bindRun rest
      cases scalarState scalar
      split at rest
      · cases rest; rfl
      cases rest; rfl
    · cases run; rfl

set_option maxHeartbeats 1800000 in
/-- Cache hits and scalar fallback preserve the slot directly. Only
an alias miss can lead to a recursive type check at the home unit. -/
theorem typeNamed {n : Nat} {key : String} {name : Ident} (ok : Passive pol)
    (ty : ∀ u (t : TypeExpr), Good (quiet k.key u) t → Walks pol (quiet k.key u) (Check.tyAt n t)) :
    Walks pol k (Check.typeNamedAt (n+1) key name) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp only
  apply Walks.bind
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply Walks.loop
    intro _ _ acc
    apply Walks.read
    intro s active
    split
    · exact Walks.pure _
    · rename_i t u hit
      have src : Good (quiet k.key u) t := active.sources.names _ _ hit
      apply Walks.read
      intro _ _
      split
      · exact Walks.pure _
      apply Walks.read
      intro _ _
      split
      · exact Walks.failure _
      apply Walks.bind
      · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
          (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
      intro _
      apply Walks.bind (declaration ok bare)
      intro next
      split
      · exact Walks.pure _
      apply Walks.bind (declaration ok (ty u t src))
      intro _; exact Walks.pure _
    · intro a y b call
      obtain ⟨_,_,q,rest⟩ := bindRun call
      cases q
      split at rest
      · obtain ⟨_,_,scalar,last⟩ := bindRun rest
        cases scalarState scalar
        split at last <;> first | contradiction | (cases last; exact .refl _)
      · contradiction
  · intro acc
    split
    case isFalse => exact Walks.failure _
    apply Walks.bind
    · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
        (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
    intro _
    exact Walks.pure _

theorem namedType {n : Nat} {name : Ident} (ok : Passive pol)
    (ty : ∀ u (t : TypeExpr), Good (quiet k.key u) t → Walks pol (quiet k.key u) (Check.tyAt n t)) :
    Walks pol k (Check.namedTypeAt (n+2) name) := by
  rw [Check.namedTypeAt.eq_def]
  dsimp only
  intro s x t run
  obtain ⟨_,_,q,call⟩ := bindRun run
  cases q
  exact typeNamed ok ty call

/-- Reduce the entire definition loop, including alias chains, to
checks of supported source types at two checker depths. -/
theorem definitions {r : Address} (ok : Passive pol)
    (ty : ∀ u (t : TypeExpr), Good (quiet r u) t → ∀ n,
      n = checkDepth ∨ n = checkDepth - 2 → Walks pol (quiet r u) (Check.tyAt n t)) :
    Walks pol (quiet r) Check.defineTypes := by
  apply defineTypes ok (fun u t good => ty u t good _ (.inl rfl))
  intro u s t name σ active run
  exact namedType (n := checkDepth - 2) (k := quiet r u) (name := name) ok
    (fun j t good => ty j t good _ (.inr rfl)) run active

end
section
variable {pol : Policy} {k : Focus} {α : Type}

private theorem printType (t : Check.Ty) : Walks pol k (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals try exact Walks.pure _
  all_goals try solve | intro s v z run; cases run; exact .refl _
  all_goals
    repeat' first
      | assumption
      | exact Walks.pure _
      | apply Walks.bind
      | apply positions
      | intro

private theorem checkResult (ok : Passive pol) (t f : Check.Ty) :
    Walks pol k (Check.resultTy t f) := by
  unfold Check.resultTy
  apply Walks.read
  intro _ _
  split
  · exact Walks.pure _
  apply Walks.bind (printType t)
  intro _
  apply Walks.bind (printType f)
  intro _
  apply Walks.read
  intro _ _
  apply Walks.bind
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  intro _
  exact Walks.pure _

private theorem readPath (p : _root_.Surface.Path) : Walks pol k (Check.qualify p) := by
  intro s x z run
  cases qualifyState run
  exact .refl _

private def FromActive (pol : Policy) (k : Focus) (s t : St) : Prop :=
  Active k t ∧ CommittedInterval pol s t

private theorem fromWalk {f : M α} {s} (h : Walks pol k f) :
    Lexical.Keeps (FromActive pol k s) f := by
  intro a pre x b run
  obtain ⟨post,step⟩ := h run pre.1
  exact ⟨post,.seq pre.2 step⟩

private theorem toWalk {f : M α} (h : ∀ s, Lexical.Keeps (FromActive pol k s) f) :
    Walks pol k f := by
  intro s x t run active
  exact h s ⟨active,.empty⟩ run

open Lean Elab Tactic in
elab "walk_type_path" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``policy).getPrefix ++ `AtPath) (fun goal => goal.assumption) g
  replaceMainGoal []

set_option maxHeartbeats 500000 in
/-- One type-checking step. A path uses only its own arguments, even when
several spelling and arity tests share the same continuation. -/
theorem typeStep {n : Nat} {t : TypeExpr} (ok : Passive pol)
    (next : ∀ t : TypeExpr, Good k t → Walks pol k (Check.tyAt n t))
    (named : ∀ nm, Walks pol k (Check.namedTypeAt n nm))
    (resolved : ∀ key nm, Walks pol k (Check.typeNamedAt n key nm))
    (bound : ∀ e neg, Good k e → Walks pol k (Check.boundConstAt n e neg))
    (inst : ∀ key args s, Good k args → Walks pol k (Check.instGenericAt n key args s))
    (good : Good k t) : Walks pol k (Check.tyAt (n+1) t) := by
  rw [Check.tyAt.eq_def]
  dsimp only
  obtain ⟨kind,s⟩ := t
  cases kind with
  | tuple ts =>
    apply Walks.bind (positions (fun t pos => next t (good.ttuple _ pos)))
    intro _; exact Walks.pure _
  | fnType => exact Walks.failure _
  | anyTrait p args =>
    apply Walks.read
    intro _ _
    split
    · apply Walks.read
      intro _ _
      split
      · exact named _
      · exact Walks.failure _
    · exact Walks.failure _
  | range l h incl =>
    apply Walks.bind (bound l false good.trange.1)
    intro _
    apply Walks.bind (bound h (!incl) good.trange.2)
    intro _; exact Walks.pure _
  | path p args =>
    dsimp -zeta only
    have items := good.tpath
    apply toWalk
    intro start
    have head : Lexical.Keeps (FromActive pol k start) (Check.tyAt n args.head!) :=
      fromWalk (next _ (Good.headBang items Good.emptyTy))
    have index : ∀ i : Nat, Lexical.Keeps (FromActive pol k start) (Check.tyAt n args[i]!) :=
      fun _ => fromWalk (next _ (Good.bang items Good.emptyTy))
    have result := fun t f => fromWalk (s := start) (k := k) (checkResult ok t f)
    have qual := fromWalk (s := start) (k := k) (pol := pol) (readPath p)
    have scope : Lexical.Keeps (FromActive pol k start) (Check.scopedPath p) := by
      intro a input y t h; cases h; exact input
    have byName := fun nm => fromWalk (s := start) (named nm)
    have byKey := fun key nm => fromWalk (s := start) (resolved key nm)
    have generic := fun key => fromWalk (s := start) (inst key args s items)
    walk_type_path

/-- Alias resolution recurses at the declaration unit. Only evaluated
range endpoints and generic instantiation leave the type traversal. -/
theorem typeWalk {r : Address} {n u : Nat} {t : TypeExpr} (ok : Passive pol)
    (bound : ∀ d, d < n → ∀ j e neg, Good (quiet r j) e →
      Walks pol (quiet r j) (Check.boundConstAt d e neg))
    (inst : ∀ d, d < n → ∀ j key args s, Good (quiet r j) args →
      Walks pol (quiet r j) (Check.instGenericAt d key args s))
    (good : Good (quiet r u) t) : Walks pol (quiet r u) (Check.tyAt n t) := by
  induction n using Nat.strongRecOn generalizing u t with
  | ind n ih =>
    have smaller : ∀ d, d < n → ∀ j t, Good (quiet r j) t →
        Walks pol (quiet r j) (Check.tyAt d t) := by
      intro d lt j t supported
      exact ih d lt (fun i h => bound i (Nat.lt_trans h lt)) (fun i h => inst i (Nat.lt_trans h lt)) supported
    cases n with
    | zero => rw [Check.tyAt.eq_def]; exact Walks.failure _
    | succ d =>
      refine typeStep ok (smaller d (by omega) u) ?_ ?_ (bound d (by omega) u)
        (inst d (by omega) u) good
      · intro nm
        cases d with
        | zero => rw [Check.namedTypeAt.eq_def]; exact Walks.failure _
        | succ d =>
          cases d with
          | zero =>
            rw [Check.namedTypeAt.eq_def]
            dsimp only
            apply Walks.bind
            · intro s x t run; cases run; exact .refl _
            intro _
            rw [Check.typeNamedAt.eq_def]
            exact Walks.failure _
          | succ d => exact namedType ok (smaller d (by omega))
      · intro key nm
        cases d with
        | zero => rw [Check.typeNamedAt.eq_def]; exact Walks.failure _
        | succ d => exact typeNamed ok (smaller d (by omega))

end
section
variable {pol : Policy} {k : Focus}

private theorem internBound {b z : St} {payload name key}
    (ok : Passive pol) (run : Check.recordBound b payload name = .ok (key,z)) :
    Carries pol (Active k) b z := by
  unfold Check.recordBound at run
  dsimp only at run
  split at run
  · contradiction
  split at run
  · split at run
    · cases run; exact .refl _
    · contradiction
  · cases run
    intro pre
    refine ⟨⟨pre.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,pre.mode⟩,?_⟩
    exact ok.change (fun s => {s with
      boundNames := s.boundNames.insert (Check.boundId b payload).key (s.boundInfo name)
      boundExprs := s.boundExprs.insert (Check.boundId b payload).key payload}) (fun _ => ⟨rfl,rfl,rfl⟩) b

/-- An endpoint value is checked under a fresh constant body. Restoring
the caller and interning either a fresh or a reused key preserve the
recording observations at the end of the child check. -/
theorem endpoint {n : Nat} {e : SExpr} {dec : Bool} (ok : Passive pol)
    (expr : Walks pol k (Check.exprAt n e (some .int))) :
    Walks pol k (Check.boundConstAt (n+1) e dec) := by
  intro b key z run
  obtain ⟨v,t,name,body,record⟩ := BodyLayout.endpointWrite run
  exact (Walks.withBody ok expr body).trans (internBound ok record)

private theorem supportedType {r : Address} (ok : Passive pol)
    (expr : ∀ d, d+1 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks pol (quiet r j) (Check.exprAt d e (some .int)))
    (inst : ∀ d, d < checkDepth → ∀ j key args s, Good (quiet r j) args →
      Walks pol (quiet r j) (Check.instGenericAt d key args s))
    {n : Nat} (le : n ≤ checkDepth) {u t} (good : Good (quiet r u) t) :
    Walks pol (quiet r u) (Check.tyAt n t) := by
  apply typeWalk ok _ (fun d h => inst d (Nat.lt_of_lt_of_le h le)) good
  intro d h j e neg input
  cases d with
  | zero => rw [Check.boundConstAt.eq_def]; exact Walks.failure _
  | succ d => exact endpoint ok (expr d (Nat.lt_of_lt_of_le h le) j e input)

theorem supportedDefinitions {r : Address} (ok : Passive pol)
    (expr : ∀ d, d+1 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks pol (quiet r j) (Check.exprAt d e (some .int)))
    (inst : ∀ d, d < checkDepth → ∀ j key args s, Good (quiet r j) args →
      Walks pol (quiet r j) (Check.instGenericAt d key args s)) :
    Walks pol (quiet r) Check.defineTypes := by
  apply definitions ok
  intro u t good n depth
  have le : n ≤ checkDepth := by rcases depth with rfl | rfl <;> omega
  exact supportedType ok expr inst le good

private theorem newType {unit : Nat} {name key : String} {kind : Check.DefKind}
    {tys : List Check.Ty} (ok : Passive pol) :
    Walks pol k (do
      let id := (← get).types.size
      modify fun (s : St) => {s with
        types := s.types.push ⟨name,kind⟩
        typeUnits := s.typeUnits.push unit
        monoTypes := ((key,tys), .def_ id) :: s.monoTypes
        monoOrigin := s.monoOrigin.insert id (key,tys)}
      return id : M Nat) := by
  apply Walks.read
  intro _ _
  apply Walks.bind
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  intro _; exact Walks.pure _

set_option maxHeartbeats 1800000 in
theorem instanceTypes {n : Nat} {key : String} {tys : List Check.Ty} {s : Span}
    (ok : Passive pol)
    (ty : ∀ u t, Good (quiet k.key u) t → Walks pol (quiet k.key u) (Check.tyAt n t)) :
    Walks pol k (Check.instTysAt (n+1) key tys s) := by
  rw [Check.instTysAt.eq_def]
  apply Walks.read
  intro _ _
  split
  · exact Walks.pure _
  apply Walks.bind (positions (fun t _ => printType t))
  intro names
  apply Walks.read
  intro b active
  split
  · rename_i item u hit
    have source : Good (quiet k.key u) item := active.sources.structs key _ hit
    apply Walks.bind (newType ok)
    intro _
    apply Walks.bind (Walks.inDeclaration ok (fieldTypes (ty u) source.1))
    intro _
    apply Walks.bind
    · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
        (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
    intro _; exact Walks.pure _
  apply Walks.read
  intro b active
  split
  · rename_i item u hit
    have source : Good (quiet k.key u) item.def_ := active.sources.types key _ hit
    cases form : item.def_ with
    | atoms => exact Walks.failure _
    | alias target =>
      rw [form] at source
      apply Walks.read
      intro _ _
      split
      · exact Walks.failure _
      apply Walks.bind
      · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
          (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
      intro _
      apply Walks.bind (Walks.inDeclaration ok (ty u target source))
      intro _
      apply Walks.bind
      · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
          (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
      intro _; exact Walks.pure _
    | variant ds =>
      rw [form] at source
      apply Walks.bind (newType ok)
      intro _
      apply Walks.bind
      · apply Walks.inDeclaration ok
        apply Walks.bind
        · apply Walks.loop
          intro c mem _
          have payload : Good (quiet k.key u) c.payload := source c mem
          dsimp only
          split
          · exact Walks.failure _
          cases p : c.payload <;> rw [p] at payload <;> apply Walks.bind
          case none.a => exact Walks.pure _
          case named.a => exact fieldTypes (ty u) payload
          case positional.a =>
            apply positions
            rintro ⟨t,j⟩ ht
            apply Walks.bind (ty u t (payload t (List.of_mem_zip ht).1))
            intro _; exact Walks.pure _
          all_goals intro _; exact Walks.pure _
        intro _; exact Walks.pure _
      intro _
      apply Walks.bind
      · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
          (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
      intro _; exact Walks.pure _
  · exact Walks.failure _


theorem generic {n : Nat} {key : String} {args : List TypeExpr} {s : Span}
    (ty : ∀ t, Good k t → Walks pol k (Check.tyAt n t))
    (inst : ∀ ts, Walks pol k (Check.instTysAt n key ts s)) (good : Good k args) :
    Walks pol k (Check.instGenericAt (n+1) key args s) := by
  rw [Check.instGenericAt.eq_def]
  apply Walks.read
  intro _ _
  dsimp only
  split
  all_goals try exact Walks.failure _
  all_goals
    apply Walks.bind (Walks.pure _)
    rintro ⟨_,_⟩
    split
    · exact Walks.failure _
    apply Walks.bind (positions (fun t mem => ty _ (good _ mem)))
    exact inst

/-- Generic arguments use the caller's scope. A cache miss may visit
the declaration unit, at a strictly smaller checker depth. -/
private theorem supportedGenerics {r : Address} (ok : Passive pol)
    (expr : ∀ d, d+1 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks pol (quiet r j) (Check.exprAt d e (some .int))) :
    ∀ d, d ≤ checkDepth → ∀ j key args s, Good (quiet r j) args →
      Walks pol (quiet r j) (Check.instGenericAt d key args s) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro le j key args s good
    have smaller : ∀ m, m < d → ∀ u t, Good (quiet r u) t →
        Walks pol (quiet r u) (Check.tyAt m t) := by
      intro m lt u t input
      apply typeWalk ok _ (fun i h => ih i (Nat.lt_trans h lt) (by omega)) input
      intro n lim l e neg src
      cases n with
      | zero => rw [Check.boundConstAt.eq_def]; exact Walks.failure _
      | succ n => exact endpoint ok (expr n (by omega) l e src)
    cases d with
    | zero => rw [Check.instGenericAt.eq_def]; exact Walks.failure _
    | succ n =>
      apply generic (smaller n (by omega) j) _ good
      intro ts
      cases n with
      | zero => rw [Check.instTysAt.eq_def]; exact Walks.failure _
      | succ n => exact instanceTypes ok (smaller n (by omega))

theorem genericDefinitions {r : Address} (ok : Passive pol)
    (expr : ∀ d, d+1 < checkDepth → ∀ j e, Good (quiet r j) e →
      Walks pol (quiet r j) (Check.exprAt d e (some .int))) :
    Walks pol (quiet r) Check.defineTypes :=
  supportedDefinitions ok expr (fun d lt => supportedGenerics ok expr d (Nat.le_of_lt lt))
end
/-- A bare stamp leaves both coercion tables alone. The shared type
rule and the write location suffice for the ordinary pair. -/
theorem pairValues (plain : a.owner = none) :
    ValueRules (policy a.unit a.span) a := by
  constructor
  · intro sp f s mode writes live away y t run
    exact Prod.ext ((typeValues plain).stamp writes live away run)
      (congrArg (fun map => map.get? (a.unit,a.span.lo,a.span.hi)) (writes run).1)
  · intro s m e x w mode h hm away
    exact (typeValues plain).value (x := x) (w := w) h hm away

private theorem boundChecks {pol : Policy} (rules : ValueRules pol a)
    (body : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.exprBodyAt d e (some .int))) :
    ∀ d, d+1 < checkDepth → ∀ j e, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.exprAt d e (some .int)) := by
  intro d lt j e good
  match d with
  | 0 | 1 =>
    intro s v z run
    obtain ⟨_,_,_,eq,_⟩ := traceExpr run
    omega
  | d+2 => exact Walks.exprAt rules good (body d (by omega) j e good)

theorem definitionBodies {pol : Policy} (ok : Passive pol) (rules : ValueRules pol a)
    (body : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.exprBodyAt d e (some .int))) :
    Walks pol (quiet a) Check.defineTypes :=
  genericDefinitions ok (boundChecks rules body)

section
variable {pol : Policy} {k : Focus} {α β : Type}

/-- Early exit from an import search returns a binding of the
importing unit. No iteration changes the checker state. -/
private theorem readLoop {xs : List α} {init out : β} {step : α → β → M (ForInStep β)}
    (run : (forIn xs init step).run b = .ok (out,z)) (P : β → Prop) (base : P init)
    (one : ∀ x ∈ xs, ∀ a y t, P a → (step x a).run b = .ok (y,t) →
      t = b ∧ (match y with | .yield v | .done v => P v)) : z = b ∧ P out := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨rfl,base⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,t,first,rest⟩ := bindRun run
    obtain ⟨rfl,next⟩ := one x (.head _) init v t base first
    cases v with
    | done => cases rest; exact ⟨rfl,next⟩
    | yield => exact ih rest next (fun y mem => one y (.tail _ mem))

private theorem importedAlias {name x} (live : Active k b)
    (run : (Check.givenType name).run b = .ok (x,z)) :
    z = b ∧ Good (k.home x.2) x.1 := by
  unfold Check.givenType at run
  simp only [Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  split at run
  · obtain ⟨y,t,loop,last⟩ := bindRun run
    rename_i imp parent used
    have source := Good.givens (Good.fromUse (live.sources.used b.cur _ used))
    have saved : t = b ∧ ∀ r, y.1 = some r → Good (k.home r.2) r.1 := by
      refine readLoop loop (fun y => ∀ r, y.1 = some r → Good (k.home r.2) r.1) (by simp) ?_
      intro g mem a v s _ step
      cases g with
      | const => cases step; exact ⟨rfl,by simp⟩
      | type =>
        dsimp only at step
        split at step
        · cases step
          refine ⟨rfl,?_⟩
          intro r eq
          cases eq
          exact Good.typedGiven (source _ mem)
        · cases step; exact ⟨rfl,by simp⟩
    split at last
    · cases last; exact ⟨saved.1,saved.2 _ (by assumption)⟩
    · contradiction
  · contradiction

private theorem typeName {name : Ident} {value : Check.TypeName}
    (ok : Passive pol) (good : Good (quiet k.key) value) :
    Walks pol k (Check.declareTypeName name value) := by
  unfold Check.declareTypeName
  split
  · exact Walks.failure _
  unfold Check.q Check.unit
  apply Walks.read
  intro _ _
  apply Walks.read
  intro _ _
  split
  · exact Walks.failure _
  apply Walks.edit ok
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  intro s h
  have src := h.sources
  exact ⟨⟨Good.insert src.names good,src.consts,src.structs,src.types,src.impls,src.builtin,
    src.model,src.specs,src.calls,src.files,src.used⟩,h.mode⟩

private theorem allocate {d : Check.TypeDef} (ok : Passive pol) :
    Walks pol k (Check.pushType d) := by
  unfold Check.pushType
  apply Walks.read
  intro _ _
  apply Walks.bind
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  intro _; exact Walks.pure _

private theorem checkParams {name params} : Walks pol k (Check.declareGeneric name params) := by
  unfold Check.declareGeneric Check.q Check.unit
  apply Walks.read
  intro _ _
  apply Walks.read
  intro _ _
  split
  · exact Walks.failure _
  apply Walks.bind
  · apply Walks.loop
    intro p _ seen
    dsimp only
    split
    · exact Walks.failure _
    · exact Walks.pure _
  intro _; exact Walks.pure _

set_option maxHeartbeats 2000000 in
/-- Declaring a generic item preserves its file unit. An abstract type
supplied via a use clause carries the importing unit instead. -/
theorem preliminaryTypes (ok : Passive pol) : Walks pol k Check.declareTypes := by
  unfold Check.declareTypes
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.loop
    intro e _ given
    dsimp only
    split
    · split
      · exact Walks.failure _
      · exact Walks.pure _
    · exact Walks.pure _
  intro _
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.loop
    intro u _ given
    apply Walks.bind
    · apply Walks.inUnit ok
      unfold Check.unit
      apply Walks.read
      intro b active
      have cur : b.cur = u := congrArg Mode.cur active.mode
      apply Walks.bind
      · apply Walks.loop
        intro item mem names
        have good := active.sources.files b.cur item mem
        rw [cur] at good
        cases item <;> try exact Walks.pure _
        case struct =>
          dsimp only
          split
          · apply Walks.bind checkParams
            intro _
            apply Walks.read
            intro s h
            have atUnit : s.cur = u := congrArg Mode.cur h.mode
            rw [atUnit]
            apply Walks.bind
            · apply Walks.edit ok
              · exact fun _ => ⟨rfl,rfl,rfl⟩
              intro t live
              have src := live.sources
              exact ⟨⟨src.names,src.consts,Good.insert src.structs (Good.putStruct good),
                src.types,src.impls,src.builtin,src.model,src.specs,src.calls,src.files,src.used⟩,live.mode⟩
            intro _; exact Walks.pure _
          unfold Check.q Check.unit
          apply Walks.read
          intro _ _
          apply Walks.bind (allocate ok)
          intro _
          apply Walks.bind (typeName ok Good.putId)
          intro _; exact Walks.pure _
        case type t =>
          dsimp only
          split
          · apply Walks.bind checkParams
            intro _
            apply Walks.read
            intro s h
            have atUnit : s.cur = u := congrArg Mode.cur h.mode
            rw [atUnit]
            apply Walks.bind
            · apply Walks.edit ok
              · exact fun _ => ⟨rfl,rfl,rfl⟩
              intro t live
              have src := live.sources
              exact ⟨⟨src.names,src.consts,src.structs,
                Good.insert src.types (Good.putType good),src.impls,src.builtin,src.model,src.specs,src.calls,src.files,src.used⟩,live.mode⟩
            intro _; exact Walks.pure _
          have src : Good (quiet k.key u) t.def_ := good
          cases form : t.def_ with
          | alias =>
            rw [form] at src
            apply Walks.read
            intro s h
            have atUnit : s.cur = u := congrArg Mode.cur h.mode
            rw [atUnit]
            apply Walks.bind (typeName (k := {k with mode.cur := u}) ok (Good.putName src))
            intro _; exact Walks.pure _
          | variant =>
            unfold Check.q Check.unit
            apply Walks.read
            intro _ _
            apply Walks.bind (allocate ok)
            intro _
            apply Walks.bind (typeName ok Good.putId)
            intro _; exact Walks.pure _
          | atoms =>
            apply Walks.read
            intro _ _
            split
            · intro s x z run live
              obtain ⟨⟨te,parent⟩,out,first,rest⟩ := bindRun run
              obtain ⟨rfl,alias⟩ := importedAlias live first
              obtain ⟨_,_,install,last⟩ := bindRun rest
              cases last
              exact typeName (k := {k with mode.cur := u}) ok (Good.putName alias) install live
            split
            · unfold Check.q Check.unit
              apply Walks.read
              intro _ _
              apply Walks.bind (allocate ok)
              intro _
              apply Walks.bind (typeName ok Good.putId)
              intro _
              apply Walks.bind
              · apply Walks.loop
                rintro ⟨_,_⟩ _ _
                apply Walks.bind
                · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
                    (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
                intro _; exact Walks.pure _
              intro _; exact Walks.pure _
            · apply Walks.read
              intro _ _
              unfold Check.modelHasInductive
              apply Walks.read
              intro _ _
              split <;> exact Walks.failure _
      intro _; exact Walks.pure _
    intro _; exact Walks.pure _
  intro _
  dsimp only
  split
  · exact Walks.failure _
  · exact Walks.pure _

end

section
variable {k : Focus} {pol : Policy}

private theorem constantsInUnit (live : Active k b) (u : Nat) :
    Good (quiet k.key u) (Check.constItems b.units[u]!.file) := by
  intro a mem
  obtain ⟨i,atFile,eq⟩ := List.mem_filterMap.mp mem
  cases i <;> cases eq
  exact live.sources.files u _ atFile

private theorem importedValue {name x}
    (run : (Check.givenConst name).run b = .ok (x,z)) : z = b := by
  have read : Lexical.Keeps (fun s => s = b) (Check.givenConst name) := by
    unfold Check.givenConst Check.unit
    walk_type_path
  exact read rfl run

set_option maxHeartbeats 1800000 in
/-- Declaring a constant retains the unit of its type. The value
is checked separately at its scheduled assignment visit. -/
theorem preliminaryConsts (ok : Passive pol) :
    Walks pol k (Check.declareConsts false) := by
  intro s x t run live
  cases x
  unfold Check.declareConsts at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨given,a,inputs,rest⟩ := bindRun run
  have eq : a = s := by
    refine (readLoop inputs (fun _ => True) trivial ?_).1
    intro entry _ _ _ _ _ one
    dsimp only at one
    repeat' first | split at one | contradiction | cases one
    all_goals exact ⟨rfl,trivial⟩
  subst a
  obtain ⟨defs,b,rows,rest⟩ := bindRun rest
  have collected : b = s ∧ Good (quiet k.key) defs := by
    refine readLoop rows (Good (quiet k.key)) Good.emptyArray ?_
    intro u _ xs y v old run
    obtain ⟨ds,f,localRun,last⟩ := bindRun run
    obtain ⟨z,items,rfl⟩ := Pass.inUnitEffect localRun
    cases last
    obtain ⟨_,_,unit,items⟩ := bindRun items
    cases unit
    obtain ⟨pairs,endUnit,push,done⟩ := bindRun items
    cases done
    have added : z = {s with cur := u} ∧ Good (quiet k.key) pairs.1 := by
      refine readLoop push (fun p => Good (quiet k.key) p.1) Good.emptyArray ?_
      intro item decl pair val v prev one
      have source := constantsInUnit live u item decl
      dsimp only at one
      split at one
      · contradiction
      split at one
      case' h_2 =>
        split at one
        case' isTrue =>
          obtain ⟨_,inner,imported,rest⟩ := bindRun one
          have same := importedValue imported
          subst inner
          clear one
          have one := rest
        case' isFalse =>
          split at one
          case h_2 =>
            obtain ⟨_,_,_,rest⟩ := bindRun one
            obtain ⟨_,_,_,err⟩ := bindRun rest
            split at err <;> contradiction
      all_goals
        cases one
        exact ⟨rfl,Good.arrayPush prev ⟨trivial,Good.putConst source⟩⟩
    obtain ⟨rfl,filled⟩ := added
    exact ⟨rfl,Good.appendArray old filled⟩
  obtain ⟨rfl,defsGood⟩ := collected
  -- With experimental lookup disabled, dependency calculation and
  -- ordering are pure. The final loop can install only supported rows.
  refine Walks.bind ?_ ?_ rest live
  · simp only [Bool.false_eq_true,↓reduceIte]
    apply toWalk
    intro b
    walk_type_path
  intro deps
  apply Walks.bind
  · apply toWalk
    intro b
    walk_type_path
  intro result
  apply Walks.bind
  · apply Walks.arrayLoop
    intro i _ _
    dsimp only
    apply Walks.bind
    · apply Walks.edit ok
      · exact fun _ => ⟨rfl,rfl,rfl⟩
      intro state active
      have src := active.sources
      have row := Good.arrayBang (i := i) defsGood ⟨trivial,Good.emptyDef⟩
      exact ⟨⟨src.names,Good.insert src.consts row.2,src.structs,src.types,src.impls,src.builtin,
        src.model,src.specs,src.calls,src.files,src.used⟩,active.mode⟩
    intro _; exact Walks.pure _
  intro _; exact Walks.pure _

end

section
variable {pol : Policy} {g : Graph} {m : String} {w : History g m st}

theorem constType {key : String} {name : Span} {d : Nat} {k : Focus} (ok : Passive pol)
    (ty : ∀ u t, Good (quiet k.key u) t → Walks pol (quiet k.key u) (Check.tyAt d t)) :
    Walks pol k (Check.constTyAt (d+1) key name) := by
  rw [Check.constTyAt.eq_def]
  dsimp only
  apply Walks.read
  intro _ _
  split
  · exact Walks.pure _
  apply Walks.read
  intro _ _
  split
  · exact Walks.failure _
  apply Walks.read
  intro s active
  split
  · rename_i row hit
    have input : Good (quiet k.key row.unit) row.item.ty := active.sources.consts _ _ hit
    apply Walks.bind
    · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
        (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
    intro _
    apply Walks.bind (Walks.inDeclaration ok (ty _ _ input))
    intro _
    apply Walks.bind
    · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
        (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
    intro _; exact Walks.pure _
  · exact Walks.failure _

theorem declarationVisits (p : Phases w) (ok : Passive pol)
    (sig : Registry.SignatureSupport (quiet a) st)
    (ty : ∀ j t, Good (quiet a j) t → Walks pol (quiet a j) (Check.tyAt (checkDepth-1) t))
    (expr : ∀ j e ty, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.expr e (some ty)))
    (run : Check.defineConsts.run b = .ok ([],p.declared)) :
    Carries pol (Active (quiet a)) b p.declared := by
  apply definedConstants ok _ expr (AssignmentSources.ofRegistry p sig) run
  intro j key sp
  exact constType (d := checkDepth-1) ok ty

end

section
variable {pol : Policy} {k : Focus}

private theorem install {name : String} {row : Check.Callable}
    (ok : Passive pol) (src : Good (quiet k.key) row) :
    Walks pol k (modify fun s : St => {s with callables := s.callables.insert name row} : M Unit) := by
  apply Walks.edit ok
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  intro s h
  have known : Good (quiet k.key) s.callables := by
    intro key value hit
    cases value with
    | formula => exact h.sources.calls _ _ _ _ hit
    | _ => trivial
  have hs := h.sources
  exact ⟨⟨hs.names,hs.consts,hs.structs,hs.types,hs.impls,hs.builtin,hs.model,hs.specs,
    registeredBodies (Good.insert known src),hs.files,hs.used⟩,h.mode⟩

private theorem fieldRead (t : Check.Ty) : Walks pol k (Check.structFields t) := by
  unfold Check.structFields
  split
  · unfold Check.defOf
    intro s v z run
    rw [StateT.run_bind,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,pure_bind] at run
    split at run <;> cases run <;> exact .refl _
  · exact Walks.pure _

/-- Registration checks ordinary signatures under the owner's self
type. Only a formula entry can make a body available by lookup. -/
private theorem headerVisit {o : Option Ident} {f : FnItem} {key : String}
    (ok : Passive pol) (src : Good (quiet a j) f)
    (ty : ∀ u (t : TypeExpr), Good (quiet a u) t → ∀ n, n ≤ checkDepth →
      Walks pol (quiet a u) (Check.tyAt n t)) :
    Walks pol (quiet a j) (commitHeader j o f key (Pass.formulaClass f)) := by
  unfold commitHeader
  apply Walks.bind
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  intro _
  cases form : Pass.formulaClass f with
  | some fair =>
    dsimp only
    split
    · intro _ _ _ bad; contradiction
    apply Walks.read
    intro s active
    have cur : s.cur = j := congrArg Mode.cur active.mode
    rw [cur]
    apply Walks.bind (install ok (Good.putFormula (k := quiet a) (u := j) src form))
    intro _; exact Walks.pure _
  | none =>
    dsimp only
    apply Walks.bind
    · cases o with
      | none => exact Walks.pure _
      | some id =>
        rw [Option.mapM_some,← bind_pure_comp]
        apply Walks.bind
        · exact namedType (n := checkDepth-2) ok (fun u t h => ty u t h _ (Nat.sub_le _ _))
        intro _; exact Walks.pure _
    intro owner
    cases self : f.selfParam <;> dsimp only
    case' some sp =>
      cases owner
      case none => intro _ _ _ bad; contradiction
    all_goals
      apply Walks.bind
      · apply Walks.loop
        rintro ⟨x,t,s⟩ mem _
        apply Walks.bind (Walks.withSelfTy ok (ty j t (src.1 _ mem) _ (Nat.le_refl _)))
        intro _; exact Walks.pure _
      intro _
      apply Walks.bind (Walks.withSelfTy ok (ty j _ src.2.1 _ (Nat.le_refl _)))
      intro ret
      cases f.kind <;> dsimp only
      case fn =>
        apply Walks.bind (install ok Good.makeFn)
        intro _; exact Walks.pure _
      case action =>
        apply Walks.read
        intro _ _
        apply Walks.bind (fieldRead _)
        intro _
        split
        · intro _ _ _ bad; contradiction
        apply Walks.bind (install ok Good.makeAction)
        intro _; exact Walks.pure _

theorem headerChecks {hs : List Header} {declaredReturns : Std.HashMap (String × String) TypeExpr}
    (ok : Passive pol) (src : Good (quiet a j) hs)
    (ty : ∀ u (t : TypeExpr), Good (quiet a u) t → ∀ n, n ≤ checkDepth →
      Walks pol (quiet a u) (Check.tyAt n t)) :
    Walks pol (quiet a j) (headerLoop j declaredReturns hs) := by
  unfold headerLoop
  apply Walks.loop
  rintro ⟨o,i,f⟩ mem ⟨⟩
  have good : Good (quiet a j) f := (src _ mem).2.2
  dsimp only
  split
  case isFalse => intro _ _ _ bad; contradiction
  apply Walks.bind
  · intro s v z run
    rw [Pass.keyRun s (o,i,f)] at run
    cases run; exact .refl _
  intro key
  apply Walks.read
  intro _ _
  split
  · intro _ _ _ bad; contradiction
  split
  · split
    · split
      · exact headerVisit ok good ty
      · apply Walks.bind
        · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
            (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
        intro _; exact headerVisit ok good ty
    · exact headerVisit ok good ty
  · exact headerVisit ok good ty
end

section
variable {pol : Policy} {k : Focus}

private theorem builtinRead (i : ImplItem) : Walks pol k (Check.builtinHead i) := by
  unfold Check.builtinHead
  split
  · exact Walks.pure _
  split
  · exact Walks.pure _
  intro s x t run
  unfold Check.q Check.unit at run
  simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind] at run
  split at run <;> cases run <;> exact .refl _

private theorem monoRead (i : ImplItem) : Walks pol k (Check.monoImpl i) := by
  unfold Check.monoImpl
  apply Walks.bind (builtinRead i)
  intro _ s v z run
  cases run
  exact .refl _

/-- Trait return types are accumulated locally. For the impl tables,
only the signatures from the current unit are needed. -/
theorem prepareHeaders {xs : List Item} (ok : Passive pol)
    (src : ∀ x ∈ xs, EntryInputs (quiet a j) x) :
    Walks pol (quiet a j) (prepareLoop j xs) := by
  unfold prepareLoop
  apply Walks.loop
  intro item mem acc
  have source := src item mem
  cases item <;> dsimp only <;> try exact Walks.pure _
  case trait =>
    split
    · apply Walks.bind
      · apply Walks.loop; intros; exact Walks.pure _
      · intro _; exact Walks.pure _
    · exact Walks.pure _
  case impl i =>
    have sig : SignatureSupport (quiet a j) i := source
    apply Walks.bind (builtinRead i)
    intro builtin
    split
    · apply Walks.bind
      · apply Walks.edit ok
        · exact fun _ => ⟨rfl,rfl,rfl⟩
        intro s h
        have hs := h.sources
        refine ⟨⟨hs.names,hs.consts,hs.structs,hs.types,hs.impls,?_,hs.model,hs.specs,
          hs.calls,hs.files,hs.used⟩,h.mode⟩
        intro p pos
        rcases List.mem_append.mp pos with old | added
        · exact hs.builtin _ old
        · cases List.mem_singleton.mp added; exact sig
      intro _; exact Walks.pure _
    · apply Walks.bind (monoRead i)
      intro mono
      split
      · apply Walks.bind
        · intro s v t run; cases run; exact .refl _
        intro key
        apply Walks.bind
        · apply Walks.edit ok
          · exact fun _ => ⟨rfl,rfl,rfl⟩
          intro s h
          have hs := h.sources
          refine ⟨⟨hs.names,hs.consts,hs.structs,hs.types,?_,hs.builtin,hs.model,hs.specs,
            hs.calls,hs.files,hs.used⟩,h.mode⟩
          intro k rows hit p pos
          simp only [Std.HashMap.get?_insert] at hit
          split at hit
          · cases hit
            rcases List.mem_append.mp pos with old | added
            · rw [Std.HashMap.getD_eq_getD_getElem?] at old
              cases decl : s.genericImpls[key]? <;> rw [decl] at old
              · contradiction
              · exact hs.impls key _ decl _ old
            · cases List.mem_singleton.mp added; exact sig
          · exact hs.impls _ _ hit _ pos
        intro _; exact Walks.pure _
      · exact Walks.pure _
end

section
variable {pol : Policy}

private theorem unitInterval {s t : St} {r} (ok : Passive pol)
    (ty : ∀ u (t : TypeExpr), Good (quiet a u) t → ∀ n, n ≤ checkDepth →
      Walks pol (quiet a u) (Check.tyAt n t))
    (headers : Headers (quiet a) s)
    (run : (registerUnit j PUnit.unit).run s = .ok (r,t)) :
    Carries pol (Active (quiet a)) s t := by
  obtain ⟨returns,y,c,_,rfl,prep,steps⟩ := unitRuns run
  intro h
  let start := {s with cur := j}
  have inputs : Active (quiet a j) start := by
    refine ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩
    change {Mode.ofState s with cur := j} = _
    rw [h.mode]; rfl
  have env : Pass.Env s start := ⟨rfl,rfl,rfl⟩
  obtain ⟨kept,cur,_⟩ := prepared prep
  have good : Good (quiet a j) (Pass.items y y.cur) := by
    rw [cur]
    exact headers.after (env.trans kept) j
  obtain ⟨active,first⟩ := prepareHeaders (j := j) ok (h.sources.files j) prep inputs
  obtain ⟨out,second⟩ := headerChecks ok good ty steps active
  refine ⟨⟨out.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
    .seq (ok.change (fun b => {b with cur := j}) (fun _ => ⟨rfl,rfl,rfl⟩) s)
      (.seq first (.seq second (ok.change (fun b => {b with cur := s.cur})
        (fun _ => ⟨rfl,rfl,rfl⟩) c)))⟩
  have home : s.cur = 0 := congrArg Mode.cur h.mode
  change {Mode.ofState c with cur := s.cur} = _
  rw [out.mode,home]; rfl

/-- Replay the actual units in order. Earlier registration can extend
the callable table, but preserves the environment used by fnItems. -/
theorem callableInterval (ok : Passive pol)
    (ty : ∀ u (t : TypeExpr), Good (quiet a u) t → ∀ n, n ≤ checkDepth →
      Walks pol (quiet a u) (Check.tyAt n t))
    (headers : Headers (quiet a) b)
    (run : Check.declareCallables.run b = .ok ((),z)) :
    Carries pol (Active (quiet a)) b z := by
  have loop := registrationRun run
  clear run
  generalize List.range b.units.size = units at loop
  induction units generalizing b with
  | nil =>
    rw [List.forIn_nil] at loop
    cases loop; exact .refl _
  | cons j js ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨r,m,one,rest⟩ := bindRun loop
    obtain ⟨rfl,stage⟩ := registeredUnit one
    exact (unitInterval ok ty headers one).trans (ih (headers.after stage.env) rest)
end

/-- Replay the committed declaration stages at their actual inputs.
The callables pass receives headers only after type definitions. -/
theorem setupActive {g m} {w : History g m st} (p : Phases w)
    (sig : Registry.SignatureSupport (quiet a) st)
    (plain : a.owner = none) (registration : AtRegistration (quiet a) w.source st)
    (body : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet a j) e →
      Walks (policy a.unit a.span) (quiet a j) (Check.exprBodyAt d e (some .int)))
    (assign : ∀ j e ty, Good (quiet a j) e →
      Walks (policy a.unit a.span) (quiet a j) (Check.exprBodyAt (checkDepth-2) e (some ty))) :
    Active (quiet a) p.declared ∧
      CommittedInterval (policy a.unit a.span) w.source p.declared := by
  obtain ⟨r,h,pre,reg,_,headers⟩ := registration
  obtain ⟨_,_,fields,spec,last⟩ := afterRegistration p pre reg
  have prefixRun := registrationPrefix (preliminaryTypes passive) (preliminaryConsts passive)
    (definitionBodies passive (pairValues plain) body) pre
  have ranges := boundChecks (pairValues plain) body
  have ty : ∀ j (t : TypeExpr), Good (quiet a j) t → ∀ n, n ≤ checkDepth →
      Walks (policy a.unit a.span) (quiet a j) (Check.tyAt n t) :=
    fun _ _ good _ le => supportedType passive ranges
      (fun d lt => supportedGenerics passive ranges d (Nat.le_of_lt lt)) le good
  have calls := callableInterval passive ty headers reg
  have finish := declarationVisits p passive sig (fun j t good => ty j t good _ (Nat.sub_le _ _)) (by
    intro j e ty good
    exact Walks.exprAt (d := checkDepth-2) (pairValues plain) good (assign j e ty good)) last
  apply prefixRun.trans (calls.trans ((derived passive fields).trans
    ((specs passive spec).trans finish)))
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
  obtain ⟨model,used⟩ := sig.resolved w
  refine ⟨⟨Good.emptyTable,Good.emptyTable,Good.emptyTable,Good.emptyTable,?_,?_,model,
    Good.emptyTable,registeredBodies Good.emptyTable,?_,used⟩,rfl⟩
  · intro key xs hit
    simp [BodyEntry.recordingStart,Std.HashMap.get?_eq_getElem?] at hit
  · intro item mem; cases mem
  · exact Entries.ofRegistry sig
section
variable {pol : Policy} {k : Focus}
open Check (ModelInfo)

/-- The spec lookup uses the qualified path in the caller. The result
carries its own unit for all subsequent expression checks. -/
theorem foundSpec {p : _root_.Surface.Path} {sp : SpecItem}
    (live : Active k b) (run : (Check.findSpec p).run b = .ok ((sp,j),z)) :
    z = b ∧ Good (quiet k.key j) sp := by
  rw [Check.findSpec,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨key,_,read,tail⟩ := bindRun run
  cases qualifyState read
  split at tail
  · rename_i row hit
    cases tail
    exact ⟨rfl,Good.forSpec (live.sources.specs _ _ hit)⟩
  · contradiction

theorem specValues {sp : SpecItem} {xs}
    (src : Good (quiet a j) sp) (run : (Check.specSettings sp j).run b = .ok (xs,z)) :
    z = b ∧ Good (quiet a j) xs := by
  rw [Check.specSettings,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  refine readLoop loop (Good (quiet a j)) Good.nil ?_
  intro e mem acc y t good one
  have input := src.specEntries e mem
  cases e <;> dsimp only at one <;> try (cases one; exact ⟨rfl,good⟩)
  split at one
  · contradiction
  split at one
  · contradiction
  cases one
  exact ⟨rfl,Good.append good (Good.cons ⟨trivial,input⟩ Good.nil)⟩

open Check (err findSpec pathText specSettings) in
theorem selectSpec {settings : Slots.Entries} {spec : Option _root_.Surface.Path}
    {next : Option (Slots.Entries × Nat × SpecItem) → M ModelInfo} {info}
    (live : Active (quiet a) b)
    (run : (match spec with
      | some p => do
        for key in ["init", "next", "fairness"] do
          if let some e := settings.lookup key then
            err e.sp s!"the model's spec, {pathText p}, gives its {key}"
        let (sp, u) ← findSpec p
        let choice ← pure (some (← specSettings sp u, u, sp))
        next choice
      | none => do
        let choice ← pure none
        next choice : M ModelInfo).run b = .ok (info,z)) :
    ∃ choice, Good (quiet a) choice ∧ (next choice).run b = .ok (info,z) := by
  split at run
  · obtain ⟨⟨⟩,_,loop,tail⟩ := bindRun run
    obtain ⟨rfl,_⟩ := readLoop loop (fun _ => True) trivial (by
      intro key _ _ _ _ _ one
      split at one
      · contradiction
      · cases one; exact ⟨rfl,trivial⟩)
    obtain ⟨⟨item,u⟩,_,read,remaining⟩ := bindRun tail
    obtain ⟨rfl,source⟩ := foundSpec live read
    obtain ⟨xs,_,values,last⟩ := bindRun remaining
    obtain ⟨rfl,input⟩ := specValues source values
    rw [pure_bind] at last
    exact ⟨_,Good.some (Good.pack input source),last⟩
  · rw [pure_bind] at run
    exact ⟨none,Good.none,run⟩

/-- A stateless model may allocate an empty state type, even when
a non-struct named State is already present. -/
theorem stateless (ok : Passive pol) (xs rs) :
    Walks pol k (Check.noStates xs rs) := by
  unfold Check.noStates
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.loop
    intro key _ _
    split
    · exact Walks.failure _
    · exact Walks.pure _
  intro _
  split
  · exact Walks.failure _
  apply Walks.read
  intro _ _
  split
  · unfold Check.defOf
    apply Walks.bind
    · apply Walks.read; intro _ _; exact Walks.pure _
    intro d
    split
    · exact Walks.pure _
    · exact Walks.bind (allocate ok) (fun _ => Walks.pure _)
  · exact Walks.bind (allocate ok) (fun _ => Walks.pure _)

theorem behaviorActions {xs : Slots.Entries} {owner name} (src : Good k xs)
    (call : ∀ e key, Good k e → Walks pol k (Check.callable e key)) :
    Walks pol k (Check.behavior xs owner name) := by
  unfold Check.behavior
  split
  · rename_i init first
    apply Walks.bind (call init "init" (Good.lookup src _ first))
    intro v
    split
    · split
      · rename_i next second
        split
        · apply Walks.bind (call next "next" (Good.lookup src _ second))
          intro w
          split
          · split
            · intro s x t run; contradiction
            · exact Walks.pure _
          · exact Walks.failure _
        · intro s x t run; contradiction
      · split <;> intro s x t run <;> contradiction
    · exact Walks.failure _
  · exact Walks.failure _

open Check (behavior noStates) in
/-- Dispatch to a spec at its own unit, or to one of the two local
model branches. Preserve the actual continuation after behavior. -/
theorem behaviorStep {settings : Slots.Entries} {rs : List Refinement} {name : Ident}
    {choice : Option (Slots.Entries × Nat × SpecItem)} {noSt : Bool}
    {next : String × String × Check.Ty → M ModelInfo} {info}
    (ok : Passive pol) (model : Good (quiet a) settings) (spec : Good (quiet a) choice)
    (call : ∀ u e key, Good (quiet a u) e → Walks pol (quiet a u) (Check.callable e key))
    (run : (match choice with
      | some (ss,u,item) => Check.inUnit u (behavior ss "spec" item.name) >>= next
      | none => if noSt then noStates settings rs >>= next
        else behavior settings "model" name >>= next : M ModelInfo).run b = .ok (info,z)) :
    ∃ x c, Carries pol (Active (quiet a)) b c ∧ (next x).run c = .ok (info,z) := by
  cases choice with
  | some value =>
    obtain ⟨xs,u,item⟩ := value
    obtain ⟨x,c,first,tail⟩ := bindRun run
    have good := Good.unpack (spec _ rfl)
    exact ⟨x,c,Walks.inUnit ok (behaviorActions good.1 (call u)) first,tail⟩
  | none =>
    dsimp only at run
    split at run
    · obtain ⟨x,c,first,tail⟩ := bindRun run
      exact ⟨x,c,stateless ok _ _ first,tail⟩
    · obtain ⟨x,c,first,tail⟩ := bindRun run
      exact ⟨x,c,behaviorActions model (call 0) first,tail⟩

open Check (err settingKeys) in
/-- The regular checker rejects contracts before resolving them, so
the settings pass is read-only for every contract resolver. -/
theorem modelValues {resolver : SExpr → M (List Check.Contract)}
    {out : ModelInfo × Slots.Entries × Option _root_.Surface.Path × List Refinement}
    (live : Active (quiet a) b)
    (run : (forIn b.model.entries (({} : ModelInfo), [], none, []) fun e acc => do
      let (info,settings,spec,refinements) := acc
      match e with
      | .set k v _ =>
        if k.text == "contracts" then
          unless false do err k.span "`contracts` requires --contract-feasibility"
          let info := { info with contracts := ← resolver v }
          return .yield (info, settings, spec, refinements)
        if !settingKeys.contains k.text then
          err k.span s!"a model has no setting {k.text}; it has {", ".intercalate settingKeys}, spec and refines"
        if (settings.lookup k.text).isSome then err k.span s!"{k.text} is set twice"
        return .yield (info,settings ++ [(k.text,v)],spec,refinements)
      | .spec p sp =>
        if spec.isSome then err sp "spec is set twice"
        return .yield (info,settings,some p,refinements)
      | .refines rs sp =>
        if !refinements.isEmpty then err sp "refines is set twice"
        return .yield (info,settings,spec,rs)
      | _ => return .yield acc :
      M (ModelInfo × Slots.Entries × Option _root_.Surface.Path × List Refinement)).run b =
        .ok (out,z)) :
    z = b ∧ Good (quiet a) out.2.1 := by
  refine readLoop run (fun r => Good (quiet a) r.2.1) Good.nil ?_
  intro e mem acc y t good one
  have entry := live.sources.model.settings e mem
  cases e <;> dsimp only at one
  all_goals repeat' first | split at one | contradiction
  all_goals cases one
  all_goals first | exact ⟨rfl,good⟩ | exact ⟨rfl,Good.append good (Good.cons ⟨trivial,entry⟩ Good.nil)⟩

end

section
variable {pol : Policy} {k : Focus} {n : Nat}

/-- The checker registers a specialized function or action, even when
its return type has formula syntax. Only the signature is checked here. -/
theorem monoHeader {f : FnItem} {key owner} (ok : Passive pol)
    (params : Good k f.params) (ret : Good k f.ret)
    (ty : ∀ t, Good k t → Walks pol k (Check.tyAt n t)) :
    Walks pol k (Check.declareMonoAt (n+1) key owner f) := by
  rw [Check.declareMonoAt.eq_def]
  dsimp only
  split
  all_goals
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨_,t,_⟩ mem _
      apply Walks.bind (ty t (params _ mem))
      intro _; exact Walks.pure _
    intro ps
    apply Walks.bind (ty _ ret)
    intro result
    apply Walks.read
    intro _ _
    apply Walks.edit ok
    · exact fun _ => ⟨rfl,rfl,rfl⟩
    intro s h
    have known : Good (quiet k.key) s.callables := by
      intro name value hit
      cases value with
      | formula => exact h.sources.calls _ _ _ _ hit
      | _ => trivial
    have hs := h.sources
    refine ⟨⟨hs.names,hs.consts,hs.structs,hs.types,hs.impls,hs.builtin,hs.model,hs.specs,
      registeredBodies (Good.insert known ?_),hs.files,hs.used⟩,h.mode⟩
    cases f.kind <;> trivial

/-- The stamp queues the generated body for a later checker visit. -/
theorem stampMethods {imp : ImplItem} {owner sub} (ok : Passive pol)
    (src : RecordingFrame.SignatureSupport (k.home j) imp)
    (ty : ∀ t, Good (k.home j) t → Walks pol (k.home j) (Check.tyAt n t)) :
    Walks pol k (Check.stampImplAt (n+2) j imp owner sub) := by
  rw [Check.stampImplAt.eq_def]
  apply Walks.bind (printType _)
  intro _
  apply Walks.inDeclaration ok
  apply Walks.withSelfTy ok
  apply Walks.bind
  · apply Walks.loop
    intro f mem _
    apply Walks.read
    intro _ _
    split
    · intro s x t run; contradiction
    obtain ⟨params,ret⟩ := src.2 f mem
    apply Walks.bind (monoHeader ok params ret ty)
    intro _
    apply Walks.bind
    · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
        (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
    intro _; exact Walks.pure _
  intro _; exact Walks.pure _
end

section
variable {pol : Policy} {k : Focus} {n : Nat}

/-- A structured pattern recurses over just the paired arguments.
The fallback checks the pattern in its declaration under the partial
substitution accumulated by the earlier arguments. -/
theorem matchMethodType {u : Nat} {params p t sub} (ok : Passive pol)
    (src : Good (k.home u) p)
    (ty : ∀ p, Good (k.home u) p → Walks pol (k.home u) (Check.tyAt n p))
    (prev : ∀ p t sub, Good (k.home u) p → Walks pol k (Check.matchPatAt n u params p t sub)) :
    Walks pol k (Check.matchPatAt (n+1) u params p t sub) := by
  rw [Check.matchPatAt.eq_def]
  dsimp only
  have fallback := Walks.inDeclaration (sub := sub) (k := k) ok (ty p src)
  split
  · rename_i path args sp
    split
    · split
      · split <;> exact Walks.pure _
      split
      · split
        case' h_5 =>
          apply Walks.read
          intro _ _
          split
          case' h_1 =>
            apply Walks.bind
            · apply Walks.inUnit ok
              unfold Check.q Check.unit
              apply Walks.bind
              · apply Walks.read; intro _ _; exact Walks.pure _
              intro _; exact Walks.pure _
            intro _
        all_goals
          apply Walks.bind (Walks.pure _)
          intro parts
          split
          · split
            · exact Walks.pure _
            apply Walks.bind
            · apply Walks.loop
              rintro ⟨pat,part⟩ pos acc
              apply Walks.bind (prev pat part _ (src.tpath _ (List.of_mem_zip pos).1))
              intro out
              split <;> exact Walks.pure _
            intro _
            split <;> exact Walks.pure _
          · exact Walks.pure _
      · exact Walks.bind fallback (fun _ => Walks.pure _)
    · exact Walks.bind fallback (fun _ => Walks.pure _)
  · exact Walks.bind fallback (fun _ => Walks.pure _)
end

section
variable {pol : Policy} {k : Focus} {n : Nat}

/-- Only a fresh origin with a matching impl can queue new bodies.
Each matcher receives its type pattern at the impl's declaring unit. -/
theorem ensureMethods {id} (ok : Passive pol)
    (pat : ∀ u names p t sub, Good (k.home u) p →
      Walks pol k (Check.matchPatAt (n+2) u names p t sub))
    (ty : ∀ u t, Good (k.home u) t → Walks pol (k.home u) (Check.tyAt n t)) :
    Walks pol k (Check.ensureMonoAt (n+3) id) := by
  rw [Check.ensureMonoAt.eq_def]
  apply Walks.read
  intro _ _
  split
  · exact Walks.pure _
  apply Walks.bind
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  intro _
  apply Walks.read
  intro _ _
  split
  case h_2 => exact Walks.pure _
  apply Walks.read
  intro s live
  split
  case h_2 => exact Walks.pure _
  rename_i impls found
  apply Walks.bind
  · apply Walks.loop
    rintro ⟨u,imp⟩ mem _
    have src := live.sources.impls _ _ found _ mem
    dsimp only
    split
    · exact Walks.pure _
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨p,t⟩ pos acc
      split
      · apply Walks.bind (pat u _ p t _ (src.1 _ (List.of_mem_zip pos).1))
        intro _; exact Walks.pure _
      · exact Walks.pure _
    intro sub
    split
    · split
      · exact Walks.pure _
      apply Walks.bind (stampMethods ok src (ty u))
      intro _; exact Walks.pure _
    · exact Walks.pure _
  intro _; exact Walks.pure _
end

section
variable {pol : Policy} {k : Focus}

/-- Reuse the type traversal at the declaration unit for both pattern
matching and newly stamped method signatures. -/
theorem registerInstance (ok : Passive pol)
    (ty : ∀ u t, Good (k.home u) t → ∀ d, d ≤ checkDepth →
      Walks pol (k.home u) (Check.tyAt d t)) (id : Nat) :
    Walks pol k (Check.ensureMono id) := by
  have matcher : ∀ d, d ≤ checkDepth → ∀ u params p t sub, Good (k.home u) p →
      Walks pol k (Check.matchPatAt d u params p t sub) := by
    intro d
    induction d with
    | zero =>
      intro _ _ _ _ _ _ _
      rw [Check.matchPatAt.eq_def]
      exact Walks.failure _
    | succ d ih =>
      intro le u params p t sub src
      exact matchMethodType ok src (fun t good => ty u t good d (by omega))
        (ih (by omega) u params)
  exact ensureMethods (n := checkDepth - 3) ok (matcher _ (by decide))
    (fun u t good => ty u t good _ (Nat.sub_le _ _))
end

section
variable {pol : Policy} {k : Focus}

/-- Resolution updates can affect the ordinary or specialized name
table and the clash flag. None of these edits changes source support. -/
theorem nameRecord (ok : Passive pol) (pos r) :
    Walks pol k (Check.noteRes pos r) := by
  intro s x t run h
  let save := fun (v b : St) =>
    { b with resAt := v.resAt, monoRes := v.monoRes, resClash := v.resClash }
  have preserved : ∀ v, Carries pol (Active k) s (save v s) := by
    intro v live
    exact ⟨⟨live.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,live.mode⟩,
      ok.change (save v) (fun _ => ⟨rfl,rfl,rfl⟩) s⟩
  have same : save t s = t := by
    simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
    repeat' first | split at run | (cases run; rfl)
  exact same ▸ preserved t h

/-- A path-only setting skips generic instantiation. Name recording
is the only possible state change during this lookup. -/
theorem pathCallable {e : SExpr} {p : _root_.Surface.Path} {key} (ok : Passive pol)
    (path : e.k = .path p) : Walks pol k (Check.callable e key) := by
  unfold Check.callable
  rw [path]
  dsimp only
  apply Walks.bind (readPath _)
  intro _
  apply Walks.bind (nameRecord ok _ _)
  intro _
  apply Walks.read
  intro _ _
  split
  · exact Walks.pure _
  · exact Walks.failure _

/-- The checker requires a plain action path for every member of
hidden, inputs and environment. -/
theorem modelActions (ok : Passive pol) (e key init next state) :
    Walks pol k (Check.actionsOf e key init next state) := by
  unfold Check.actionsOf
  apply Walks.bind
  · unfold Check.reached
    apply Walks.read
    intro _ _
    exact Walks.pure _
  intro reached
  apply Walks.bind
  · apply Walks.loop
    intro v _ ids
    split
    · rename_i p path
      apply Walks.bind (pathCallable ok path)
      rintro ⟨name,c⟩
      repeat' first | (intro s x t run; contradiction) | exact Walks.pure _ | split
    · exact Walks.failure _
  intro _; exact Walks.pure _

/-- A generic model reference uses the same range checks as setup.
It enters method registration only if instantiation returns a definition. -/
theorem modelCallable {e : SExpr} {what : String} (ok : Passive pol) (src : Good (quiet a j) e)
    (ranges : ∀ d, d+1 < checkDepth → ∀ u x, Good (quiet a u) x →
      Walks pol (quiet a u) (Check.exprAt d x (some .int))) :
    Walks pol (quiet a j) (Check.callable e what) := by
  have mono := registerInstance (k := quiet a j) ok (fun _ _ good _ le =>
    supportedType ok ranges (fun d lt => supportedGenerics ok ranges d (Nat.le_of_lt lt)) le good)
  unfold Check.callable
  dsimp only
  split
  · rename_i p ts m eq
    have good := src.ofExpr
    rw [eq] at good
    apply Walks.bind (readPath p)
    intro base
    apply Walks.read
    intro _ _
    split
    · apply Walks.bind (supportedGenerics ok ranges checkDepth (Nat.le_refl _) j base ts _
        good.takeExprKind_genericPath.2)
      intro ty
      split
      · apply Walks.bind (mono _)
        intro _
        unfold Check.defOf
        apply Walks.bind
        · apply Walks.read; intro _ _; exact Walks.pure _
        intro _
        apply Walks.bind (nameRecord ok _ _)
        intro _
        apply Walks.read
        intro _ _
        split
        · exact Walks.pure _
        · exact Walks.failure _
      · rw [eq]; exact Walks.failure _
    · rw [eq]; exact Walks.failure _
  · split
    · rename_i p path
      have plain := pathCallable (k := quiet a j) (key := what) ok path
      unfold Check.callable at plain
      rw [path] at plain
      exact plain
    · exact Walks.failure _
end

section
variable {pol : Policy}

/-- The referenced spec supplies both the behavior and the fairness
expressions. The refinement map is resolved in the caller's unit. -/
theorem refinementStep (ok : Passive pol)
    (ranges : ∀ d, d+1 < checkDepth → ∀ u x, Good (quiet a u) x →
      Walks pol (quiet a u) (Check.exprAt d x (some .int)))
    (fair : ∀ u e state, Good (quiet a u) e →
      Walks pol (quiet a u) (Check.fairnessIn e state 0))
    (r state) : Walks pol (quiet a) (Check.refinement r state) := by
  intro s x t run live
  unfold Check.refinement at run
  obtain ⟨⟨sp,j⟩,_,read,readTail⟩ := bindRun run
  obtain ⟨rfl,src⟩ := foundSpec live read
  obtain ⟨settings,_,values,second⟩ := bindRun readTail
  obtain ⟨rfl,good⟩ := specValues src values
  obtain ⟨⟨ik,nk,high⟩,c,action,rest⟩ := bindRun second
  have first : Carries pol (Active (quiet a)) _ c := Walks.inUnit (k := quiet a) ok
    (behaviorActions (owner := "spec") (name := sp.name) good
      (fun _ _ h => modelCallable ok h ranges)) action
  have fs : Good (quiet a j) (((settings.lookup "fairness").map Check.listOf).getD []) :=
    Good.getD (Good.optionMap (Good.lookup good) (fun _ e => Good.listOf e)) Good.nil
  clear run readTail second
  refine first.trans ?_ live
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  split at rest
  case' isTrue =>
    obtain ⟨mk,_,path,tail⟩ := bindRun rest
    cases qualifyState path
    obtain ⟨⟨⟩,b,edit,after⟩ := bindRun tail
    have pre : Carries pol (Active (quiet a)) c b := by
      cases edit
      intro h
      exact ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩,
        ok.change (fun s => {s with refined := s.refined.push ⟨settings,j,high,ik,nk,mk⟩})
          (fun _ => ⟨rfl,rfl,rfl⟩) c⟩
    refine pre.trans ?_
    replace rest := after
  all_goals
    obtain ⟨nf,z,loop,tail⟩ := bindRun rest
    refine Carries.trans (Walks.inUnit ok ?_ loop) ?_
    · apply Walks.bind
      · apply Walks.loop
        intro e mem _
        apply Walks.bind (Walks.withBody ok (fair j e high (fs _ mem)))
        intro _; exact Walks.pure _
      intro _; exact Walks.pure _
    rw [StateT.run_bind,StateT.run_get,pure_bind] at tail
    obtain ⟨_,_,path,last⟩ := bindRun tail
    cases qualifyState path
    dsimp only at last
    repeat' first | split at last | (cases last; exact .refl _)
                  | (obtain ⟨_,_,_,bad⟩ := bindRun last; contradiction)
end

section
variable {pol : Policy} {k : Focus}

theorem modelExpectation (v info noSt) : Walks pol k (Check.expectSetting v info noSt) := by
  unfold Check.expectSetting
  apply toWalk
  intro start
  have qual := fun p => fromWalk (s := start) (k := k) (pol := pol) (readPath p)
  walk_type_path
end

section
variable {pol : Policy}

/-- A committed model run preserves the recording frame provided
the integer bounds and the three formula entry checks preserve it.
The proof uses the checker's own setting loops and continuations. -/
theorem modelLowering (ok : Passive pol)
    (ranges : ∀ d, d+1 < checkDepth → ∀ u x, Good (quiet a u) x →
      Walks pol (quiet a u) (Check.exprAt d x (some .int)))
    (temporal : ∀ u x state, Good (quiet a u) x →
      Walks pol (quiet a u) (Check.temporal x state 0 false none))
    (fair : ∀ u x state, Good (quiet a u) x →
      Walks pol (quiet a u) (Check.fair x state 0))
    (entry : ∀ u x state, Good (quiet a u) x →
      Walks pol (quiet a u) (Check.fairnessIn x state 0)) :
    Walks pol (quiet a) (Check.lowerModel false) := by
  intro s info t run live
  unfold Check.lowerModel at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨result,b,settings,rest⟩ := bindRun run
  clear run
  obtain ⟨rfl,model⟩ := modelValues live settings
  obtain ⟨choice,spec,after⟩ := selectSpec live rest
  obtain ⟨⟨init,next,ret⟩,c,first,tail⟩ := behaviorStep ok model spec
    (fun _ _ _ good => modelCallable ok good ranges) after
  clear settings rest after
  obtain ⟨⟨⟩,m,write,more⟩ := bindRun tail
  clear tail
  have edit : Carries pol (Active (quiet a)) c m := by
    cases write
    intro h
    exact ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩,
      ok.change (fun s => {s with stateTy := some ret}) (fun _ => ⟨rfl,rfl,rfl⟩) c⟩
  refine first.trans (edit.trans ?_) live
  refine (show Walks pol (quiet a) _ from ?_) more
  clear more
  -- Name the remaining continuations and prove each once, starting
  -- with the final refinement and expectation checks.
  extract_lets hidden inputs predicates fairness terminal checks assumptions shape log enabled actions
  have lists : ∀ u (xs : Slots.Entries), Good (quiet a u) xs →
      Good (quiet a u) (((xs.lookup "fairness").map Check.listOf).getD []) :=
    fun _ _ h => Good.getD (Good.optionMap (Good.lookup h) (fun _ e => Good.listOf e)) Good.nil
  have fairStep : ∀ i, Walks pol (quiet a) (fairness () i) := by
    intro i
    unfold fairness
    extract_lets refinements
    have finish : ∀ x, Walks pol (quiet a) (refinements x) := by
      intro x
      unfold refinements
      apply Walks.bind
      · apply Walks.loop
        intro r _ info
        apply Walks.bind (refinementStep ok ranges entry _ _)
        rintro ⟨_,_⟩
        exact Walks.pure _
      intro _
      split
      · apply Walks.bind (modelExpectation _ _ _)
        intro _
        apply Walks.bind
        · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
            (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
        intro _; exact Walks.pure _
      · exact Walks.pure _
    cases choice with
    | some row =>
      obtain ⟨xs,u,item⟩ := row
      have good := (Good.unpack (spec _ rfl)).1
      apply Walks.bind _ finish
      apply Walks.inUnit ok
      apply Walks.bind
      · apply Walks.loop
        intro e mem _
        apply Walks.bind (Walks.withBody ok (entry u _ ret (lists u xs good _ mem)))
        intro _; exact Walks.pure _
      intro _; exact Walks.pure _
    | none =>
      apply Walks.bind
      · apply Walks.loop
        intro e mem _
        apply Walks.bind (Walks.withBody ok (entry 0 _ ret (lists 0 _ model _ mem)))
        intro _; exact Walks.pure _
      intro _; exact finish ()
  have properties : ∀ i, Walks pol (quiet a) (terminal () i) := by
    intro i
    unfold terminal
    extract_lets props
    have saved : ∀ x, Walks pol (quiet a) (props x) := by
      intro x
      unfold props
      split
      · rename_i v hit
        have values := Good.listOf (Good.lookup model _ hit)
        apply Walks.bind _ fairStep
        apply Walks.loop
        intro e mem info
        apply Walks.bind
        · apply Walks.withBody ok
          split
          · rename_i p path
            intro s x t run live
            rw [StateT.run_bind,StateT.run_get,pure_bind] at run
            obtain ⟨name,_,read,rest⟩ := bindRun run
            cases qualifyState read
            split at rest
            · rename_i item fairness u hit
              -- Only an installed formula exposes its body, at its own unit.
              have tail := Good.blockTail (live.sources.calls _ _ _ _ hit)
              obtain ⟨_,_,call,last⟩ := bindRun rest
              cases last
              refine Walks.inUnit ok ?_ call live
              split
              · exact fair u _ _ tail
              · exact temporal u _ _ tail
            · contradiction
            · contradiction
          · apply Walks.bind (temporal 0 e ret (values _ mem))
            intro _; exact Walks.pure _
        rintro ⟨name,f⟩
        dsimp only
        repeat' first | exact Walks.pure _ | (intro s x t run; contradiction) | split
      · exact fairStep _
    split
    · rename_i v hit
      dsimp only
      split
      · intro s x t run; contradiction
      apply Walks.bind (modelCallable ok (Good.lookup model _ hit) ranges)
      rintro ⟨_,_⟩
      repeat' first | exact saved () | (intro s x t run; contradiction) | split
    · exact saved ()
  have pred : ∀ key n, Walks pol (quiet a) (predicates key n) := by
    intro key n
    unfold predicates
    split
    · rename_i v hit
      have values := Good.listOf (Good.lookup model _ hit)
      apply Walks.bind
      · apply Walks.loop
        intro e mem ids
        apply Walks.bind (modelCallable ok (values _ mem) ranges)
        rintro ⟨name,c⟩
        repeat' first | exact Walks.pure _ | (intro s x t run; contradiction) | split
      intro _; exact Walks.pure _
    · exact Walks.pure _
  have collect : ∀ i, Walks pol (quiet a) (checks () i) := by
    intro i
    unfold checks
    -- Invariants, inductive predicates, constraints, step properties
    -- and step constraints all use this same collector.
    iterate 5
      apply Walks.bind (pred _ _)
      intro _
    extract_lets deadlock symmetry
    have flag : Walks pol (quiet a) (deadlock ()) := by
      unfold deadlock
      split
      · split
        · exact properties _
        · intro s x t run; contradiction
      · exact properties _
    have atoms : Walks pol (quiet a) (symmetry ()) := by
      unfold symmetry
      split
      · apply Walks.bind
        · apply Walks.loop
          intro e _ _
          split
          · apply Walks.read
            intro _ _
            apply Walks.bind (readPath _)
            intro _
            split
            · apply Walks.bind
              · unfold Check.defOf; apply Walks.read; intro _ _; exact Walks.pure _
              intro _
              split
              · exact Walks.pure _
              · intro s x t run; contradiction
            · intro s x t run; contradiction
          · intro s x t run; contradiction
        intro _; exact flag
      · exact flag
    split
    · rename_i v hit
      apply Walks.bind (modelCallable ok (Good.lookup model _ hit) ranges)
      rintro ⟨_,_⟩
      repeat' first | exact atoms | (intro s x t run; contradiction) | split
    · exact atoms
  have assume : Walks pol (quiet a) (assumptions ()) := by
    unfold assumptions
    split
    · rename_i v hit
      apply Walks.bind _ collect
      apply Walks.loop
      intro e mem _
      apply Walks.bind (modelCallable ok ((Good.listOf (Good.lookup model _ hit)) _ mem) ranges)
      rintro ⟨_,_⟩
      repeat' first | exact Walks.pure _ | (intro s x t run; contradiction) | split
    · exact collect _
  have logs : Walks pol (quiet a) (log ()) := by
    unfold log
    split
    · split
      · rename_i p path
        apply Walks.bind (pathCallable ok path)
        rintro ⟨_,_⟩
        repeat' first | exact assume | (intro s x t run; contradiction) | split
      · intro s x t run; contradiction
    · exact assume
  have io : ∀ xs, Walks pol (quiet a) (actions () xs) := by
    intro xs
    unfold actions
    extract_lets env
    have environment : ∀ flag, Walks pol (quiet a) (env () flag) := by
      intro flag
      unfold env
      split
      · dsimp only
        split
        · intro s x t run; contradiction
        apply Walks.bind (modelActions ok _ _ _ _ _)
        intro _
        split
        · intro s x t run; contradiction
        · exact logs
      · exact logs
    split
    · apply Walks.bind (modelActions ok _ _ _ _ _)
      intro _
      split
      · intro s x t run; contradiction
      · exact environment enabled
    · exact environment inputs
  split
  · exact Walks.bind (modelActions ok _ _ _ _ _) io
  · exact io hidden
end

section
variable {pol : Policy} {k : Focus}

private theorem captureRead (e) : Walks pol k (Check.captures e) := by
  apply Walks.query
  intro b
  unfold Check.captures
  lexical_effect

/-- A temporal predicate or changes view checks the declared parameters
before running the expression in a fresh function body. -/
theorem formulaFunction {ps : List Param} {e : SExpr} (ok : Passive pol)
    (params : Good k ps) (state ret what)
    (ty : ∀ t, Good k t → Walks pol k (Check.ty t))
    (body : Walks pol k (Check.expr e ret)) :
    Walks pol k (Check.liftFn ps e state ret what) := by
  unfold Check.liftFn
  split
  · intro _ _ _ run; contradiction
  apply Walks.bind (captureRead _)
  intro caps
  apply Walks.bind
  · apply Walks.loop
    rintro ⟨n,t,_⟩ mem inner
    apply Walks.bind (ty t (params _ mem).takeParam_mk)
    intro _
    apply Walks.bind (Walks.expectTy _ _ _)
    intro _; exact Walks.pure _
  intro _
  apply Walks.bind
  · apply Walks.loop
    rintro ⟨_,_⟩ _ _
    exact Walks.pure _
  intro _
  apply Walks.withBody ok
  apply Walks.bind body
  intro _; exact Walks.pure _

/-- A fairness action closure has one parameter and re-enters the
step checker with the captured locals. -/
theorem formulaAction {ps : List Param} {e : SExpr} (ok : Passive pol)
    (params : Good k ps) (state)
    (ty : ∀ t, Good k t → Walks pol k (Check.ty t))
    (body : Walks pol k (Check.stepBranch e state)) :
    Walks pol k (Check.liftAction ps e state) := by
  unfold Check.liftAction
  split
  · apply Walks.bind (captureRead _)
    intro caps
    apply Walks.bind (ty _ (params _ (.head _)).takeParam_mk)
    intro _
    apply Walks.bind (Walks.expectTy _ _ _)
    intro _
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨_,_⟩ _ _
      exact Walks.pure _
    intro _
    exact Walks.withBody ok body
  · intro _ _ _ run; contradiction

/-- Fairness and temporal quantifiers both enter names at full fuel.
The domain checks run three levels below that entry. -/
theorem formulaNames {bs : List SBinder} (ok : Passive pol) (src : Good k bs)
    (expr : ∀ e, Good k e → Walks pol k (Check.exprAt (checkDepth-3) e none))
    (ty : ∀ t, Good k t → Walks pol k (Check.tyAt (checkDepth-3) t)) (whose) :
    Walks pol k (Check.names bs whose) :=
  Walks.namesAt (Walks.binderDomains ok src expr ty (fun p t => Walks.letPatternAt ok _ p t .none))
end

section
variable {pol : Policy}

/-- The calls out of formula recursion. Only quantifier domains
use reduced expression and type depth. -/
structure FormulaCalls (pol : Policy) (a : Address) : Prop where
  expr : ∀ j d, d ≤ checkDepth → ∀ e w, Good (quiet a j) e →
    Walks pol (quiet a j) (Check.exprAt d e w)
  ty : ∀ j d, d ≤ checkDepth → ∀ t, Good (quiet a j) t →
    Walks pol (quiet a j) (Check.tyAt d t)
  branch : ∀ j e state, Good (quiet a j) e →
    Walks pol (quiet a j) (Check.stepBranch e state)

/-- Lists and quantifiers descend at the same reference depth.
A path or a zero-argument call follows an installed formula at its
declaring unit. Both fairness primitives select supported arguments. -/
theorem fairnessEntries (ok : Passive pol) (calls : FormulaCalls pol a)
    (n : Nat) (state : Check.Ty) (j e depth) (src : Good (quiet a j) e) :
    Walks pol (quiet a j) (Check.fairnessInAt n e state depth) := by
  induction n generalizing j e depth with
  | zero => rw [Check.fairnessInAt.eq_def]; exact Walks.failure _
  | succ n ih =>
    rw [Check.fairnessInAt.eq_def]
    dsimp only
    split
    · intro _ _ _ run; contradiction
    have h := src.ofExpr
    split
    · rename_i items eq
      rw [eq] at h
      apply Walks.bind
      · apply Walks.loop
        intro x mem _
        apply Walks.bind (ih j x depth (h.takeExprKind_seq _ mem))
        intro _; exact Walks.pure _
      intro _; exact Walks.pure _
    · rename_i bs stmts tail pos eq
      rw [eq] at h
      obtain ⟨binders,body⟩ := h.takeExprKind_quant
      split
      · apply Walks.bind (formulaNames ok binders
          (fun e good => calls.expr j _ (Nat.sub_le _ _) e none good)
          (calls.ty j _ (Nat.sub_le _ _)) _)
        intro _; exact ih j tail depth body.unwrapBlock.2
      · intro _ _ _ run; contradiction
    · apply Walks.bind (readPath _)
      intro key
      apply Walks.bind (nameRecord ok _ _)
      intro _
      apply Walks.read
      intro s live
      split
      · rename_i item u hit
        exact Walks.inUnit ok (ih u _ _ (Good.blockTail (live.sources.calls _ _ _ _ hit)))
      · exact Walks.failure _
    · rename_i p pos args eq
      rw [eq] at h
      have inputs := h.takeExprKind_call.2
      split
      case h_3 =>
        apply Walks.read
        intro s live
        apply Walks.bind (readPath _)
        intro key
        split
        · rename_i item u hit
          split
          · exact Walks.inUnit ok (ih u _ _ (Good.blockTail (live.sources.calls _ _ _ _ hit)))
          · exact Walks.failure _
        · exact Walks.failure _
      all_goals
        intro s x t run
        obtain ⟨⟨act,view⟩,_,collect,rest⟩ := bindRun run
        clear run
        -- Argument collection is read-only. Retain the provenance
        -- of both outputs across the loop, including named changes.
        have selected := readLoop collect
          (fun pair => Good (quiet a j) pair.1 ∧ Good (quiet a j) pair.2)
          ⟨Good.none,Good.none⟩
        obtain ⟨rfl,action,changes⟩ := selected (by
          rintro ⟨name,value⟩ mem ⟨first,second⟩ y t ⟨one,two⟩ hit
          have val := (inputs _ mem).takeArg_mk
          dsimp only at hit
          repeat' first | split at hit | contradiction | (cases hit; exact ⟨rfl,Good.some val,two⟩)
                        | (cases hit; exact ⟨rfl,one,Good.some val⟩))
        dsimp only at rest action changes
        refine (show Walks pol (quiet a j) _ from ?_) rest
        clear rest
        split
        · have valid := action.unsome.ofExpr
          split
          case' h_1 =>
            apply Walks.bind (readPath _)
            intro key
            apply Walks.bind (nameRecord ok _ _)
            intro _
            apply Walks.read
            intro s _
            split
            case' h_1 =>
              split
              case isFalse => intro _ _ _ run; contradiction
            case h_2 => intro _ _ _ run; contradiction
          case' h_2 ps body shape =>
            rw [shape] at valid
            obtain ⟨params,source⟩ := valid.takeExprKind_closure
            apply Walks.bind (formulaAction ok params state (calls.ty j _ (Nat.le_refl _))
              (calls.branch j body state source))
            intro _
          case h_3 => intro _ _ _ run; contradiction
          all_goals
            split
            · split
              · rename_i ps body shape
                have valid := changes.unsome.ofExpr
                rw [shape] at valid
                obtain ⟨params,source⟩ := valid.takeExprKind_closure
                split
                · intro _ _ _ run; contradiction
                · exact Walks.withBody ok (formulaFunction ok params state none _
                    (calls.ty j _ (Nat.le_refl _)) (calls.expr j _ (Nat.le_refl _) _ _ source))
              · exact Walks.failure _
            · exact Walks.pure _
        · exact Walks.failure _
    all_goals exact Walks.failure _

theorem fairFormula (ok : Passive pol) (calls : FormulaCalls pol a)
    (n : Nat) (state : Check.Ty) (j e depth) (src : Good (quiet a j) e) :
    Walks pol (quiet a j) (Check.fairAt n e state depth) := by
  rw [Check.fairAt.eq_def]
  cases n with
  | zero => exact Walks.failure _
  | succ n =>
    apply Walks.bind (fairnessEntries ok calls n state j e depth src)
    intro _; exact Walks.pure _
end

section
variable {pol : Policy} {k : Focus}

private theorem stateQuery (p pos) : Walks pol k (Check.stateFormula p pos) := by
  apply Walks.query
  intro start
  unfold Check.stateFormula
  generalize checkDepth = n
  induction n generalizing p <;> rw [Check.stateFormulaAt.eq_def] <;>
    dsimp only <;> lexical_effect

private theorem historyQuery (p pos) : Walks pol k (Check.historyPredicate p pos) := by
  apply Walks.query
  intro start
  unfold Check.historyPredicate
  generalize checkDepth = n
  induction n generalizing p <;> rw [Check.historyPredicateAt.eq_def] <;>
    dsimp only <;> lexical_effect

private theorem branchQuery (name changes pos) :
    Walks pol k (Check.branchingOp name changes pos) := by
  apply Walks.query
  intro start
  unfold Check.branchingOp
  lexical_effect

private theorem positionsQuery (args) : Walks pol k (Check.positional args) := by
  apply Walks.query
  intro start
  unfold Check.positional
  lexical_effect

private theorem walkIf {α : Type} {p : Prop} [Decidable p] {x y : M α}
    (yes : p → Walks pol k x) (no : ¬p → Walks pol k y) :
    Walks pol k (if p then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- Temporal operators check their operands in the caller. A registered
formula instead re-enters its own unit with incremented reference depth. -/
theorem temporalCall (ok : Passive pol) (calls : FormulaCalls pol a)
    (n : Nat) (state : Check.Ty)
    (ih : ∀ j e depth around changes, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.temporalAt n e state depth around changes))
    (j callee args pos depth around changes)
    (src : Good (quiet a j) (_root_.Surface.Expr.mk (.call callee args) pos)) :
    Walks pol (quiet a j)
      (Check.temporalAt (n+1) (.mk (.call callee args) pos) state depth around changes) := by
  have inputs := src.ofExpr.takeExprKind_call.2
  have argCheck : ∀ i : Nat, Walks pol (quiet a j)
      (Check.temporalAt n args[i]!.value state depth true changes) :=
    fun _ => ih _ _ _ _ _ (Good.argValue (Good.bang inputs Good.hole))
  rw [Check.temporalAt.eq_def]
  dsimp only
  by_cases deep : depth > 32
  · rw [ite_eq_left deep]; intro _ _ _ run; contradiction
  rw [ite_eq_right deep,
    show (_root_.Surface.Expr.mk (.call callee args) pos).k = .call callee args from rfl]
  dsimp only
  split
  case h_2 => exact Walks.failure _
  apply Walks.bind (positionsQuery _)
  intro _
  apply Walks.read
  intro _ _
  apply Walks.bind (readPath _)
  intro _
  apply walkIf
  · intro _
    apply walkIf
    · intro _ _ _ _ run; contradiction
    intro _
    split
    · have outer := (inputs _ (.head _)).takeArg_mk.ofExpr
      split
      · rename_i ep sp eargs eq
        rw [eq] at outer
        have goals := outer.takeExprKind_call.2
        apply walkIf
        · intro _
          split
          · have goal := (goals _ (.head _)).takeArg_mk
            rw [pure_bind]
            apply Walks.bind (ih j _ depth true none goal)
            intro _
            split
            · exact Walks.pure _
            · intro _ _ _ run; contradiction
          · intro _ _ _ run; contradiction
        · intro _ _ _ _ run; contradiction
      · intro _ _ _ run; contradiction
    · intro _ _ _ run; contradiction
  · intro _
    split
    · rename_i since eq
      apply walkIf
      · intro _ _ _ _ run; contradiction
      intro _
      split <;> apply walkIf
      all_goals try (intro _ _ _ _ run; contradiction)
      all_goals
        intro _
        apply Walks.bind
        · apply Walks.loop
          intro i _ _
          apply Walks.bind (argCheck i)
          intro p
          apply Walks.bind (historyQuery p _)
          intro _; exact Walks.pure _
        intro _; exact Walks.pure _
    · apply Walks.bind (branchQuery _ _ _)
      intro branch
      apply walkIf
      · intro _
        apply walkIf
        · intro _ _ _ _ run; contradiction
        intro _
        apply Walks.bind (argCheck 0)
        intro _
        apply Walks.bind (stateQuery _ _)
        intro _; exact Walks.pure _
      intro _
      split
      · apply Walks.bind (argCheck 0)
        intro _
        split <;> exact Walks.pure _
      · apply Walks.bind (argCheck 0)
        intro _
        split
        · intro _ _ _ run; contradiction
        · exact Walks.pure _
      · apply Walks.bind (argCheck 0)
        intro _
        apply Walks.bind (argCheck 1)
        intro _
        split
        · apply Walks.bind (stateQuery _ _)
          intro _
          apply Walks.bind (stateQuery _ _)
          intro _; exact Walks.pure _
        · split
          · intro _ _ _ run; contradiction
          · exact Walks.pure _
      all_goals try first | exact Walks.failure _ | exact fairFormula ok calls n state j _ depth src
      apply Walks.read
      intro b active
      apply Walks.bind (readPath _)
      intro k
      split
      · rename_i item u hit
        split
        · exact Walks.inUnit ok (ih u _ _ around changes
            (Good.blockTail (active.sources.calls _ _ _ _ hit)))
        · exact Walks.failure _
      · rename_i item u hit
        split
        · exact Walks.inUnit ok (fairFormula ok calls n state u _ _
            (Good.blockTail (active.sources.calls _ _ _ _ hit)))
        · exact Walks.failure _
      · exact Walks.failure _

/-- Temporal fuel decreases on syntax children and registered calls.
The checker supplies the lexical scope for quantified formulas. -/
theorem temporalFormula (ok : Passive pol) (calls : FormulaCalls pol a)
    (n : Nat) (state : Check.Ty) (j e depth around changes) (src : Good (quiet a j) e) :
    Walks pol (quiet a j) (Check.temporalAt n e state depth around changes) := by
  induction n generalizing j e depth around changes with
  | zero => rw [Check.temporalAt.eq_def]; exact Walks.failure _
  | succ n ih =>
    obtain ⟨kind,pos⟩ := e
    have good := src.ofExpr
    dsimp only [_root_.Surface.Expr.k] at good
    cases kind
    case call => exact temporalCall ok calls n state ih _ _ _ _ _ _ _ src
    all_goals
      rw [Check.temporalAt.eq_def]
      dsimp only [_root_.Surface.Expr.k]
      apply walkIf
      · intro _ _ _ _ run; contradiction
      intro _
      try exact Walks.failure _
    case within.no k block _ =>
      cases block
      dsimp only
      apply walkIf
      case no => intro _ _ _ _ run; contradiction
      intro _
      apply Walks.bind (ih j _ depth around (some k) good.takeExprKind_within.unwrapBlock.2)
      intro p
      apply Walks.bind (stateQuery p _)
      intro _; exact Walks.pure _
    case unary.no op x _ =>
      cases op <;> dsimp only <;> try exact Walks.failure _
      apply Walks.bind (ih j _ depth around changes good.takeExprKind_unary)
      intro p
      split <;> exact Walks.pure _
    case binary.no op l r _ =>
      split
      · intro _ _ _ run; contradiction
      apply Walks.bind (ih j l depth around changes good.takeExprKind_binary.1)
      intro _
      apply Walks.bind (ih j r depth around changes good.takeExprKind_binary.2)
      intro _
      split
      · apply Walks.bind (stateQuery _ _)
        intro _
        apply Walks.bind (stateQuery _ _)
        intro _; exact Walks.pure _
      split
      · apply Walks.bind (historyQuery _ _)
        intro _
        apply Walks.bind (historyQuery _ _)
        intro _; exact Walks.pure _
      · exact Walks.pure _
    case quant.no q bs block _ =>
      cases block
      dsimp only
      obtain ⟨binders,body⟩ := good.takeExprKind_quant
      split
      · intro _ _ _ run; contradiction
      split
      · apply Walks.scope ok
        apply Walks.bind (formulaNames ok binders
          (fun e good => calls.expr j _ (Nat.sub_le _ _) e none good)
          (calls.ty j _ (Nat.sub_le _ _)) _)
        intro _
        apply Walks.bind (ih j _ depth around changes body.unwrapBlock.2)
        intro _
        split
        · intro _ _ _ run; contradiction
        · exact Walks.pure _
      · intro _ _ _ run; contradiction
    case any.no bs b _ => cases bs <;> exact Walks.failure _
    case block.no b _ =>
      obtain ⟨stmts,tail,sp⟩ := b
      cases stmts
      · exact ih j _ depth around changes good.takeExprKind_block.unwrapBlock.2
      · exact Walks.failure _
    case closure.no ps body _ =>
      split
      · intro _ _ _ run; contradiction
      obtain ⟨params,child⟩ := good.takeExprKind_closure
      apply Walks.bind (captureRead _)
      intro _
      apply Walks.bind (formulaFunction ok params state (some .bool) _
        (calls.ty j _ (Nat.le_refl _)) (calls.expr j _ (Nat.le_refl _) body _ child))
      intro _; exact Walks.pure _
    case path.no p _ =>
      apply Walks.read
      intro s active
      apply Walks.bind (readPath _)
      intro name
      split
      · repeat' first | exact Walks.pure _ | (intro _ _ _ run; contradiction) | split
      · rename_i item u hit
        exact Walks.inUnit ok (ih u _ (depth+1) around changes
          (Good.blockTail (active.sources.calls _ _ _ _ hit)))
      · rename_i item u hit
        exact Walks.inUnit ok (fairFormula ok calls n state u _ (depth+1)
          (Good.blockTail (active.sources.calls _ _ _ _ hit)))
      · exact Walks.failure _
end

end Ordinary

/-- A frame for either observed table suffices at the omitted source.
The start is empty and neither the recursion check nor the effects
update can install a recording after the second drain. -/
theorem Registry.FormulaOverlap.absent {key j sp read}
    (overlap : Registry.FormulaOverlap st key j sp)
    (selected : BodyLimits.roots st = .ok rs)
    (table : read = ordinaryType ∨ read = ordinaryWant)
    (frame : OrdinaryFrame read st) : read st j sp = none := by
  obtain ⟨_,_,w,_⟩ := overlap.source
  obtain ⟨p⟩ := phases w
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have keep := frame p j sp (overlap.signatureSupport inj rfl rfl)
    (overlap.registeredBodySupport inj rfl rfl) (overlap.directWritesApart p uniq rfl rfl)
  have finish : read st j sp = read p.drained j sp := by
    rw [← p.finished]
    rcases table with rfl | rfl
    · have out := congrArg (fun s => ordinaryType s j sp) w.output
      exact out
    · have out := congrArg (fun s => ordinaryWant s j sp) w.output
      exact out
  rw [finish,keep]
  have start := w.input
  generalize w.source = source at start ⊢
  unfold resolve at start
  split at start <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult start
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨_,_⟩,_,c⟩ := bindResult b
  obtain ⟨_,_,d⟩ := bindResult c
  obtain ⟨_,_,last⟩ := bindResult d
  cases last
  rcases table with rfl | rfl <;> simp [ordinaryType,ordinaryWant]

theorem skippedWritesOfFrame (selected : BodyLimits.roots st = .ok rs)
    (state : c.st = st) (frame : OrdinaryFrame ordinaryType st) : SkippedWrites rs c := by
  intro i b op l r sp w n path kind queued overlap
  rw [state] at overlap ⊢
  exact overlap.absent selected (.inl rfl) frame

theorem booleanFallbackOfFrame (selected : BodyLimits.roots st = .ok rs)
    (state : c.st = st) (frame : OrdinaryFrame ordinaryWant st) : BooleanFallback rs c := by
  intro i b op l r sp w n z path flat tree queued overlap
  rw [state] at overlap ⊢
  exact overlap.absent selected (.inr rfl) frame

/-- A type frame alone also rules out ordinary coercions. -/
theorem booleanFallbackOfTypeFrame (selected : BodyLimits.roots st = .ok rs)
    (state : c.st = st) (frame : OrdinaryFrame ordinaryType st) : BooleanFallback rs c := by
  intro i b op l r sp w n z path flat tree queued overlap
  obtain ⟨_,_,checked⟩ := path.checkedModel
  rw [state] at overlap ⊢
  have empty := overlap.absent selected (.inl rfl) frame
  have miss := mt ((Coercion.checked checked).1 (c.unit,sp.lo,sp.hi))
    (by simpa [ordinaryType] using empty)
  simpa using miss

end

/-- Shared facts at actual visits. A left-first comparison visits its
right operand through the inner check and sibling join. BodyUse keeps
that continuation as well as the full traces supplied by ExprReached. -/
structure Observations (rs : RequestRoots st) (c : Cx) : Prop where
  scans : ScanTrace rs c
  bounds : DirectLiteralBounds rs c
  logic : BooleanFallback rs c
  sites : VisitSites rs c
  skipped : SkippedWrites rs c
  typedPrefix : FlatTyped rs c
  names : ∀ {i b p s w r u v z n Φ Γ τ},
    BodyUse rs i b (.mk (.path p) s) w r u v z n Φ Γ c τ →
    c.wantAtRec c.unit s = none → PathInfo b c p r.ty τ
  field : FieldRecording rs c

/-- The match step consumes only the visited occurrence. In particular,
it need not supply PatternHistory for arms skipped by dispatch. The
implementation in BodyExprIndices uses statement proofs downstream
of this induction. -/
structure MatchHistory (d n : Nat) (c : Cx) (b : St) (x : SExpr) (arms : List Arm)
    (sp : Span) (w : Option Check.Ty) (v : V) (z : St) : Prop where
  translate : ∀ {st : St} {rs : RequestRoots st} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty} {result out},
    BodyUse rs (d+1) b (.mk (.match_ x arms) sp) w v z result out (n+1) Φ Γ c τ →
    ScopedDescent rs d Φ Γ c → TypeHistory rs c → c.wantAtRec c.unit sp = none →
    RecordedLayout c sp τ → ∃ term, tr (n+1) Φ Γ c (.mk (.match_ x arms) sp) = .ok ⟨τ,term⟩

/-- Each remaining expression rule gets the same strictly smaller
induction hypothesis. Rows supply children only, including the base
and the scoped field children for a computed spread. -/
structure CoreRules (rs : RequestRoots st) (c : Cx) : Prop extends Observations rs c where
  meet : ∀ {i b e w r u v z n Φ Γ τ dst},
    BodyUse rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = some dst → MeetInputs n Φ Γ c e τ dst
  remaining : ∀ {i b e w r u v z n Φ Γ τ},
    BodyUse rs (i+1) b e w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit e.sp = none → Pending c r.ty e.k →
    Ready (n+1) Φ Γ c e τ
  conditional : ∀ {i b test yes other s w r u v z n Φ Γ τ walk j a hint y},
    BodyUse rs (i+1) b (.mk (.if_ test yes (some other)) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none →
    IfScan walk c n test yes other → i = j+1 → IfFirst j b w test yes other a hint y →
    IfBranches n Φ Γ c τ yes other
  row : ∀ {i b p args gs base s w r u v z n Φ Γ τ},
    BodyUse rs (i+1) b (.mk (.struct p args gs base) s) w r u v z (n+1) Φ Γ c τ →
    Descent rs i Φ Γ c → c.wantAtRec c.unit s = none → ¬ Pending c r.ty (.struct p args gs base) →
    RowWork u n c s r.ty τ gs base

structure Rules (rs : RequestRoots st) (c : Cx) : Prop extends CoreRules rs c where
  branches : ∀ {i b x arms s w raw u v z n Φ Γ τ},
    BodyUse rs (i+1) b (.mk (.match_ x arms) s) w raw u v z (n+1) Φ Γ c τ →
    c.wantAtRec c.unit s = none → MatchHistory i n c b x arms s w raw u

/-- The induction extends its starting context only at visited pattern
bodies, named lets, sequence accumulators, computed spreads, guarded map values and subset tests. -/
inductive NestedScopes (rs : RequestRoots st) (root : Cx) : Cx → Prop where
  | here : NestedScopes rs root root
  | named {parent d b ss tail p sp w n i a cx u e t k}
      (prev : NestedScopes rs root parent)
      (block : ValuePath rs parent (d+3) b (.mk (.block (.mk ss tail p)) sp) w (n+1))
      (depth : d = i+1) (enter : Check.enter.run b = .ok ((),a))
      (pos : NameVisit i tail w parent a ss n cx u e t k)
      (visit : ValuePath rs cx i u e t k) : NestedScopes rs root cx
  | thenBody {parent d b test yes other sp w n i u hint y j ss tail p a cx z e t k}
      (prev : NestedScopes rs root parent)
      (cond : ValuePath rs parent (d+3) b (.mk (.if_ test yes (some other)) sp) w (n+1))
      (depth : d = i+1) (first : IfFirst i b w test yes other u hint y)
      (shape : yes = .mk ss tail p) (inner : i = j+1) (enter : Check.enter.run u = .ok ((),a))
      (pos : NameVisit j tail hint parent a ss (n-1) cx z e t k)
      (visit : ValuePath rs cx j z e t k) : NestedScopes rs root cx
  | sequence {parent d b x filter sp w n a e t k}
      (prev : NestedScopes rs root parent)
      (leaf : ValuePath rs parent (d+3) b (.mk (.seqOf x [] filter) sp) w n)
      (visit : ValuePath rs parent.deeper d a e t k) : NestedScopes rs root parent.deeper
  | spread {parent i b p args gs base sp w n j a e t k}
      (prev : NestedScopes rs root parent)
      (record : ValuePath rs parent i b (.mk (.struct p args gs (some base)) sp) w n)
      (visit : ValuePath rs parent.deeper j a e t k) : NestedScopes rs root parent.deeper
  | guarded {parent d b xs sp w n a e t k}
      (prev : NestedScopes rs root parent)
      (map : ValuePath rs parent (d+3) b (.mk (.map xs) sp) w n)
      (visit : ValuePath rs parent.deeper d a e t k) : NestedScopes rs root parent.deeper
  | subset {parent d b l r sp w n j a t k}
      (prev : NestedScopes rs root parent)
      (test : ValuePath rs parent (d+3) b (.mk (.binary .le l r) sp) w n)
      (visit : ValuePath rs parent.deeper j a l t k) : NestedScopes rs root parent.deeper
  | enter {parent t σ arms p e k cx i b w}
      (prev : NestedScopes rs root parent)
      (scope : ArmContext parent t σ arms p e (k+1) cx)
      (visit : ValuePath rs cx i b e w k) : NestedScopes rs root cx

structure Cases (rs : RequestRoots st) (c : Cx) : Prop extends Rules rs c where
  nested : ∀ {cx}, NestedScopes rs c cx → cx ≠ c → Rules rs cx

theorem Cases.budget (laws : Cases rs c) : PathBudget rs c := laws.scans.budgetAt

/-- Guard and pattern-guard composition use the state after this
exact visit. The checker run alone proves preservation, with no
stability assumption in Cases. -/
theorem Cases.stable (_laws : Cases rs c) (_path : ValuePath rs c i b e w n)
    (run : (Check.exprAt i e w).run b = .ok (v,z)) : Preserves b z :=
  exprPreserves run

theorem pathTerm {p : _root_.Surface.Path}
    (frame : Frame st b Γ c) (plain : c.wantAtRec c.unit s = none)
    (layout : Front.lay st Front.layDepth r.ty = some τ)
    (info : PathInfo b c p r.ty τ) (done : ¬ Pending c r.ty (.path p)) :
    ∃ t, tr (n+2) Φ Γ c (.mk (.path p) s) = .ok ⟨τ,t⟩ := by
  unfold PathInfo at info
  cases hit : c.resAtRec c.unit p.span with
  | none => rw [hit] at info; contradiction
  | some res =>
    rw [hit] at info
    cases res with
    | fn => contradiction
    | const k => exact False.elim (done ⟨k,hit⟩)
    | local_ x =>
      obtain ⟨_,visible⟩ := info
      obtain ⟨σ,lay,term⟩ := lexicalRead (Φ := Φ) (k := n) (sp := s) frame plain hit visible
      rw [layout] at lay
      cases lay
      exact term
    | atom tid idx =>
      have eq : τ = .atom := info
      subst τ
      refine ⟨Tm.atomLit (c.atomBase tid + idx),?_⟩
      rw [tr,plain]
      change trPath (n+1) Φ Γ c p.span s = _
      rw [trPath]
      simp only [Cx.res,hit] <;> rfl
    | ctor t j =>
      obtain ⟨ts,payload,slot,rfl⟩ := info
      have read : c.res p.span = .ok (.ctor t j) := by rw [Cx.res,hit]; rfl
      obtain ⟨_,term⟩ := BodyRecords.constructorPath (Φ := Φ) (Γ := Γ) (sp := s) (k := n)
        read payload slot
      exact ⟨_,by rw [tr,plain]; exact term⟩

set_option maxHeartbeats 1600000 in
/-- Structural translation at a checked occurrence. Descent can only
call the induction hypothesis at smaller intrinsic checker depth. -/
theorem Cases.translate (casesAt : Cases rs c)
    (visit : ExprReached rs i b e w r u v z (n+1) Φ Γ c τ) :
    Ready (n+1) Φ Γ c e τ := by
  let root := c
  refine bodyInduction visit.selected visit.body (fun i b x w r m => ∀ y q n Δ cx t,
    NestedScopes rs root cx → BodyUse rs i b x w r m y q (n+1) Φ Δ cx t →
    Ready (n+1) Φ Δ cx x t)
    ?_ v z n Γ root τ .here visit.useBody
  intro d b kind sp w raw mid checked _ ih value last k Γ c target under here
  have atScope : ∀ {cx}, NestedScopes rs root cx → Rules rs cx := by
    intro cx nested
    by_cases same : cx = root
    · rw [same]; exact casesAt.toRules
    · exact casesAt.nested nested same
  have laws := atScope under
  have step : ∀ {cx}, NestedScopes rs root cx → ∀ Δ, Descent rs d Φ Δ cx := by
    intro cx inScope Δ
    have rules := atScope inScope
    exact ⟨here.selected,here.scan,here.functions,rules.scans.budgetAt,rules.bounds,
      fun j le b x w a m y z n t h => ih j le b x w a m h.finish.body y z n Δ cx t inScope h⟩
  have go := step under Γ
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  have history : TypeHistory rs c := VisitSites.history laws.sites here.selected here.scan
  have recording : LayoutRecording rs c := TypeHistory.layouts history here.selected go.budget
  have read : RecordedLayout c sp target := here.directRead recording layout
  by_cases plain : c.wantAtRec c.unit sp = none
  case neg =>
    obtain ⟨dst,want⟩ := Option.ne_none_iff_exists'.mp plain
    exact (laws.meet here go want).ready here.path.unmet here.site read want
  by_cases pending : Pending c raw.ty kind
  · exact laws.remaining here go plain pending
  by_cases setForm : ∃ es, kind = .set es
  · obtain ⟨es,rfl⟩ := setForm
    exact go.setTerm plain here.toFrame here.path checked layout (collectionRead read)
  apply readyOfValue (e := .mk kind sp) setForm
  cases kind with
  | bool x =>
    obtain ⟨_,ty,h⟩ := checkedBool (Φ := Φ) (Γ := Γ) (k := k) checked plain
    rw [ty] at layout
    cases layout
    exact ⟨_,h⟩
  | int => exact integerTerm checked layout read plain (PathBudget.digits go.budget here.path)
  | bitVec => exact suffixTerm checked layout read plain (PathBudget.digits go.budget here.path)
  | selfValue =>
    obtain ⟨x,σ,name,lay,bound⟩ := here.toFrame.selfPresent (Δ := Γ) checked (fun _ _ h => h)
    rw [layout] at lay
    cases lay
    exact ⟨_,receiver plain name bound⟩
  | path p =>
    have enough := (go.budget here.path).2.2.1 p .simple
    cases k with
    | zero => omega
    | succ => exact pathTerm here.toFrame plain layout (laws.names here plain) pending
  | genericPath _ _ member =>
    cases member with
    | none =>
      rw [Check.exprBodyAt.eq_def] at checked
      simp only [_root_.Surface.Expr.k] at checked
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun checked
      contradiction
    | some => exact False.elim (pending trivial)
  | field x f =>
    have stored : c.resAtRec c.unit f.span = none := Classical.byContradiction pending
    obtain ⟨_,lay,term⟩ := go.storedTerm history laws.field plain stored here.toFrame here.path checked
    rw [layout] at lay
    cases lay
    exact term
  | struct p args gs base =>
    refine here.recordTerm go history plain pending ?_ (laws.row here go plain pending)
    rintro x rfl j a e t k visit
    exact step (.spread under here.path visit)
  | component =>
    obtain ⟨σ,lay,term⟩ := go.componentTerm (TypeHistory.bases history here.selected go.budget) plain here.toFrame here.path checked
    rw [layout] at lay
    cases lay
    exact term
  | index => exact go.indexTerm recording plain here.toFrame here.path checked layout
  | tuple => exact go.tupleTerm plain here.toFrame here.path checked layout
  | range =>
    obtain ⟨ty,term⟩ := go.intervalTerm plain here.toFrame here.path checked
    rw [ty] at layout
    cases layout
    exact term
  | unary op x =>
    cases op with
    | not =>
      obtain ⟨ty,term⟩ := go.notTerm plain here.toFrame here.path checked history
      rw [ty] at layout
      cases layout
      exact term
    | neg =>
      exact go.negativeTerm plain here.toFrame here.path checked layout read recording
  | binary op l h =>
    cases op with
    | implies | or | and =>
      obtain ⟨ty,term⟩ := go.binaryLogic (by simp [Logical])
        (booleanOfWrites here.selected laws.sites here.finalState laws.logic) plain here.toFrame here.path checked
      rw [ty] at layout
      cases layout
      exact term
    | lt | gt | ge | xor | shl | shr =>
      exact go.scalarTerm (by constructor) recording plain here.toFrame here.path checked layout
    | add | mul | div | rem =>
      exact go.arithmeticTerm (by constructor) recording (flatOfWrites here.selected laws.sites laws.skipped) plain
        here.toFrame here.path checked layout
    | eq | ne =>
      obtain ⟨ty,term⟩ := go.equalityTerm (by constructor) recording plain here.toFrame here.path checked
      rw [ty] at layout
      cases layout
      exact term
    | le =>
      obtain ⟨ty,term⟩ := go.lessTerm recording plain here.toFrame here.path checked
        (fun visit => step (.subset under here.path visit))
      rw [ty] at layout
      cases layout
      exact term
    | union | intersect | sub | concat =>
      exact go.typedTerm (by constructor) recording laws.typedPrefix plain
        here.toFrame here.path checked layout
    | in_ =>
      obtain ⟨ty,term⟩ := go.memberTerm recording (VisitSites.ranges laws.sites here.selected) plain here.toFrame here.path checked
      rw [ty] at layout
      cases layout
      exact term
  | set xs => exact False.elim (setForm ⟨xs,rfl⟩)
  | map =>
    have buffer : EntryDescent rs d Φ c :=
      ⟨here.path.entrySpace,fun path => step (.guarded under here.path path)⟩
    exact go.mapTerm buffer plain here.toFrame here.path checked layout (collectionRead read)
  | seq => exact go.seqTerm plain here.toFrame here.path checked layout (collectionRead read)
  | match_ =>
    have descend : ScopedDescent rs d Φ Γ c :=
      ⟨go,fun scope path => step (.enter under scope path)⟩
    exact (laws.branches here plain).translate here descend history plain read
  | block b =>
    obtain ⟨ss,tail,p⟩ := b
    have names : NamedLets c ss := Classical.byContradiction pending
    apply go.namedBlock plain here.toFrame here.path checked layout names
    intro i a cx u e t n depth enter pos visit
    have nested := NestedScopes.named under here.path depth enter pos visit
    exact ⟨TypeHistory.layouts (VisitSites.history (atScope nested).sites here.selected here.scan) here.selected (step nested Γ).budget,
      step nested⟩
  | seqOf x bs filter =>
    cases bs with
    | nil =>
      exact go.seqLeaf plain here.toFrame here.path checked layout (collectionRead read)
        (fun visit => step (.sequence under here.path visit))
    | cons b bs =>
      have node := (go.budget here.path).2.2.2
      have first : SeqHead c b := node.2.1
      exact False.elim (pending first)
  | setOf | mapOf => exact False.elim (pending (go.budget here.path).2.2.2)
  | if_ test yes tail =>
    obtain ⟨other,rfl,visits⟩ := (go.budget here.path).2.2.2
    obtain ⟨walk,seen⟩ := visits plain
    obtain ⟨j,a,hint,y,depth,first,shape,last⟩ := valueChainRun checked
    have branches := laws.conditional here go plain seen depth first
    apply go.ifTerm plain here.toFrame here.path depth first seen (collectionRead read)
      ((shape _ _).trans layout) last branches
    intro i ss tail p m cx z e t n shape inner enter pos visit
    have nested := NestedScopes.thenBody under here.path depth first shape inner enter pos visit
    exact ⟨TypeHistory.layouts (VisitSites.history (atScope nested).sites here.selected here.scan) here.selected (step nested Γ).budget,
      step nested⟩
  | call | method | quant =>
    exact False.elim (pending trivial)
  | floatLit | charLit | strLit =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,here.ordinary] at checked
    contradiction
  | guardedMatch => exact False.elim (go.budget here.path).2.2.2
  | hole | try_ | within | random | closure | lambda =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    contradiction
  | any bs _ =>
    cases bs <;> rw [Check.exprBodyAt.eq_def] at checked <;>
      simp only [_root_.Surface.Expr.k] at checked <;> contradiction

/-- Cross the two recording wrappers at the exact source input state. -/
theorem Cases.atVisit (laws : Cases rs c) (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ()) (path : ValuePath rs c i b e w n)
    (frame : Frame st b Γ c) (run : (Check.exprAt i e w).run b = .ok (v,z))
    (layout : Front.lay st Front.layDepth v.ty = some τ) : Ready n .empty Γ c e τ := by
  obtain ⟨j,raw,mid,rfl,trace⟩ := traceExpr run
  obtain ⟨site,room,_⟩ := laws.budget path
  cases n with
  | zero => contradiction
  | succ => exact laws.translate ⟨trace,frame,selected,scan,path,rfl,site,layout⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
