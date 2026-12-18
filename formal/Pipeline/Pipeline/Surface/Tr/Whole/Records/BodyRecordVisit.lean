import Pipeline.Surface.Tr.Whole.Records.BodyRecordRow

/-! F0019, #440. Record construction checks the declared fields,
then the explicit values or shorthand names, then the spread base. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem Result firstMissingField budget typed resolved fields resolution splitRun eachScan stop missing site)
open BodyLimits.Failure (visit valueSite charge resolutionClash expected)

namespace RecordVisit

def direct (c : ScanCx) : Check.Ty → Option (List Check.Field)
  | .def_ i => match c.st.types[i]? with
    | some {kind := .struct fs, ..} => some fs
    | _ => none
  | _ => none

variable {c : ScanCx} {p : Problem} {s z : Span} {d n : Nat} {ty : Check.Ty}
  {path : _root_.Surface.Path} {args : List TypeExpr} {rows : List Row} {base : Option Expr}
  {kind : BodyLimits.Kind} {child : Child}

theorem fieldsRun : fields c ty path = (do
    if let some fs := direct c ty then return fs
    let some (_,fs) := c.literalCtor ty (← resolution c path.span)
      | missing c path.span "variant constructor"
    return fs) := by
  cases ty <;> try rfl
  case def_ i =>
    simp only [fields,direct]
    cases c.st.types[i]? with
    | none => rfl
    | some item => cases item with | mk _ k => cases k <;> rfl

inductive LookupIssue (cx : ScanCx) (t : Check.Ty) (pos : Span) : BodyLimits.Kind → Prop where
  | conflict (variant : direct cx t = none) (clash : resolutionClash cx pos = true) :
      LookupIssue cx t pos (.limit .siteConflict)
  | absent (variant : direct cx t = none) (clean : resolutionClash cx pos = false)
      (miss : cx.literalCtor t (resolved cx pos) = none) :
      LookupIssue cx t pos .missingRecord

theorem LookupIssue.rejects (why : LookupIssue c ty path.span kind) {fs} :
    fields c ty path ≠ .ok fs := by
  intro ok
  rw [fieldsRun,PathVisit.resolutionRun] at ok
  cases why with
  | conflict variant clash => rw [variant,clash] at ok; contradiction
  | absent variant _ miss =>
    simp only [variant] at ok
    split at ok
    · contradiction
    simp only [Bind.bind,Except.bind,miss] at ok
    contradiction

theorem lookupFailure (bad : fields c ty path = .error p) :
    Located c path.span p ∧ LookupIssue c ty path.span p.kind := by
  rw [fieldsRun,PathVisit.resolutionRun] at bad
  cases variant : direct c ty with
  | some fs => rw [variant] at bad; contradiction
  | none =>
    simp only [variant] at bad
    split at bad
    · cases bad
      exact ⟨⟨rfl,rfl,rfl⟩,.conflict variant (by assumption)⟩
    simp only [Bind.bind,Except.bind] at bad
    cases miss : c.literalCtor ty (resolved c path.span) with
    | none =>
      rw [miss] at bad
      cases bad
      exact ⟨⟨rfl,rfl,rfl⟩,.absent variant (Bool.eq_false_iff.mpr (by assumption)) miss⟩
    | some item => rw [miss] at bad; contradiction


private def loop (d : Nat) (c : ScanCx) (n : Nat) (s : Span) (decl : List Check.Field)
    (rows : List Row) (base : Option Expr) : Result := do
  for (x,v) in rows do
    let some f := decl.find? (·.name == x.text) | missing c x.span x.text
    match v with
    | some e => BodyLimits.Failure.destination d c (n-1) f.ty e
    | none =>
      match ← resolution c x.span with
      | some (.const k) => stop c x.span .constantShorthand k
      | some (.atom ..) => stop c x.span .atomShorthand x.text
      | some (.local_ _) =>
        if natNested f.ty then
          let some src := typed c x.span | stop c x.span .nestedNatShorthand x.text
          BodyLimits.conversion c x.span 64 src f.ty
      | some (.ctor ..) => budget c x.span (n-1) "constructor shorthand"
      | _ => missing c x.span "shorthand resolution"
  match base with
  | some b => expected d c n b
  | none =>
    if let some f := firstMissingField decl rows then stop c s .literalFields f.name

private theorem loopRun {decl} : loop d c n s decl rows base = (do
    for r in rows do row d c n decl r
    match base with
    | some b => expected d c n b
    | none =>
      if let some f := firstMissingField decl rows then stop c s .literalFields f.name) := by
  unfold loop
  congr 2
  funext ⟨name,v⟩ _
  simp only [row]
  cases found : decl.find? (·.name == name.text) with
  | none => rfl
  | some f =>
    cases v with
    | some => rfl
    | none =>
      simp only [shorthand,bind_assoc]
      congr 1
      funext r
      cases r with
      | none => rfl
      | some res =>
        cases res <;> try rfl
        cases natNested f.ty <;> cases typed c name.span <;> rfl

def run (d : Nat) (c : ScanCx) (n : Nat) (s : Span) (path : _root_.Surface.Path)
    (rows : List Row) (base : Option Expr) : Result := do
  let some t := typed c s | missing c s "record type"
  if let .option _ := t then stop c s .optionStruct (Check.pathText path)
  let decl ← fields c t path
  budget c s n "record fields"
  loop d c n s decl rows base

theorem valueRun (clean : site c s = .ok ()) (room : charge c s < n) :
    visit (d+1) c n (.value (.mk (.struct path args rows base) s)) =
      run d c (valueBudget c n s) s path rows base := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk (.struct path args rows base) s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      run d c (valueBudget c n s) s path rows base) := by rfl
  rw [eq,clean,paid]
  rfl


inductive Issue (cx : ScanCx) (fuel : Nat) (sp : Span) (name : _root_.Surface.Path) (rs : List Row)
    (spread : Option Expr) : Span → BodyLimits.Kind → Prop where
  | absent (miss : typed cx sp = none) : Issue cx fuel sp name rs spread sp .missingRecord
  | option (read : typed cx sp = some (.option t)) : Issue cx fuel sp name rs spread sp (.limit .optionStruct)
  | lookup (read : typed cx sp = some t) (why : LookupIssue cx t name.span reason) :
      Issue cx fuel sp name rs spread name.span reason
  | spent (short : fuel = 0) : Issue cx fuel sp name rs spread sp (.limit .bodyFuel)
  | field {r : Row} (read : typed cx sp = some t) (found : fields cx t name = .ok decl)
      (mem : r ∈ rs) (why : RowIssue cx fuel decl r reason) :
      Issue cx fuel sp name rs spread r.1.span reason
  | incomplete (read : typed cx sp = some t) (found : fields cx t name = .ok decl)
      (noBase : spread = none) (miss : firstMissingField decl rs = some f) :
      Issue cx fuel sp name rs spread sp (.limit .literalFields)

inductive Edge (cx : ScanCx) (fuel : Nat) (sp : Span) (name : _root_.Surface.Path) (rs : List Row) :
    Option Expr → Child → Prop where
  | field (read : typed cx sp = some t) (found : fields cx t name = .ok decl)
      (mem : r ∈ rs) (edge : RowEdge cx fuel decl r item) : Edge cx fuel sp name rs b item
  | spread : Edge cx fuel sp name rs (some b) (.expected cx fuel b)

theorem Issue.kinds (why : Issue c n s path rows base z kind) :
    kind = .missingRecord ∨ ∃ tag, kind = .limit tag := by
  cases why with
  | field _ _ _ why => exact why.kinds
  | lookup _ why => cases why <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩
  | absent => exact .inl rfl
  | _ => exact .inr ⟨_,rfl⟩

theorem Edge.state (edge : Edge c n s path rows base child) : child.state = c.st := by
  cases edge with
  | spread => rfl
  | field _ _ _ edge => cases edge; rfl

private theorem passed (ok : run d c n s path rows base = .ok ()) :
    ∃ t decl, typed c s = some t ∧ (∀ u, t ≠ .option u) ∧ fields c t path = .ok decl ∧
      n ≠ 0 ∧ (∀ r ∈ rows, row d c n decl r = .ok ()) ∧
      (base = none → firstMissingField decl rows = none) ∧
      ∀ b, base = some b → expected d c n b = .ok () := by
  unfold run at ok
  split at ok <;> try contradiction
  rename_i t read
  split at ok <;> try contradiction
  obtain ⟨decl,found,rest⟩ := splitRun ok
  obtain ⟨_,paid,rest⟩ := splitRun rest
  rw [loopRun] at rest
  obtain ⟨_,items,last⟩ := splitRun rest
  refine ⟨t,decl,read,?_,found,?_,eachScan items,?_,?_⟩
  · assumption
  · intro short; rw [short] at paid; contradiction
  · rintro rfl
    cases miss : firstMissingField decl rows with
    | none => rfl
    | some f => simp [miss,stop] at last
  · intro b eq; rw [eq] at last; exact last

/-- Without a base, a successful visit supplies every declared field,
including any added after the literal's original checker visit. -/
theorem fieldCoverage {t decl}
    (ok : visit (d+1) c n (.value (.mk (.struct path args rows none) s)) = .ok ())
    (read : typed c s = some t) (found : fields c t path = .ok decl) :
    ∀ f ∈ decl, ∃ r ∈ rows, r.1.text = f.name := by
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) clean room] at ok
  obtain ⟨_,_,ty,_,lookup,_,_,full,_⟩ := passed ok
  cases Option.some.inj (read.symm.trans ty)
  cases Except.ok.inj (found.symm.trans lookup)
  intro f mem
  have present := List.find?_eq_none.mp (full rfl) f mem
  simpa [List.any_eq_true] using present

theorem Issue.rejects (why : Issue c (valueBudget c n s) s path rows base z kind) :
    visit (d+1) c n (.value (.mk (.struct path args rows base) s)) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) clean room] at ok
  obtain ⟨_,_,read,plain,found,paid,items,full,_⟩ := passed ok
  cases why with
  | absent miss => exact nomatch (read.symm.trans miss)
  | option hit => exact plain _ (Option.some.inj (read.symm.trans hit))
  | lookup hit why =>
    cases Option.some.inj (read.symm.trans hit)
    exact why.rejects found
  | spent short => exact paid short
  | field hit decl mem why =>
    cases Option.some.inj (read.symm.trans hit)
    cases Except.ok.inj (found.symm.trans decl)
    exact why.rejects (items _ mem)
  | incomplete hit decl noBase miss =>
    cases Option.some.inj (read.symm.trans hit)
    cases Except.ok.inj (found.symm.trans decl)
    exact nomatch (full noBase).symm.trans miss

theorem Edge.passes (edge : Edge c (valueBudget c n s) s path rows base child)
    (ok : visit (d+1) c n (.value (.mk (.struct path args rows base) s)) = .ok ()) :
    child.run d = .ok () := by
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) clean room] at ok
  obtain ⟨_,_,read,_,found,_,items,_,last⟩ := passed ok
  cases edge with
  | spread => exact last _ rfl
  | field hit decl mem edge =>
    cases Option.some.inj (read.symm.trans hit)
    cases Except.ok.inj (found.symm.trans decl)
    exact edge.passes (items _ mem)


theorem failure (bad : run d c n s path rows base = .error p) :
    (∃ z, Located c z p ∧ Issue c n s path rows base z p.kind) ∨
      ∃ child, Edge c n s path rows base child ∧ child.run d = .error p := by
  unfold run at bad
  cases read : typed c s <;> simp only [read] at bad
  case none =>
    cases bad
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.absent read⟩
  split at bad
  · cases bad
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.option (by assumption)⟩
  rcases failedBind bad with lookup | ⟨decl,found,rest⟩
  · obtain ⟨loc,why⟩ := lookupFailure lookup
    exact .inl ⟨_,loc,.lookup read why⟩
  rcases failedBind rest with paid | ⟨_,_,rest⟩
  · cases n with
    | zero =>
      cases paid
      exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.spent rfl⟩
    | succ => contradiction
  rw [loopRun] at rest
  rcases failedBind rest with items | ⟨_,_,last⟩
  · obtain ⟨r,mem,err⟩ := failedEach items
    rcases rowFailure err with ⟨loc,why⟩ | ⟨_,edge,err⟩
    · exact .inl ⟨_,loc,.field read found mem why⟩
    exact .inr ⟨_,.field read found mem edge,err⟩
  cases base with
  | none =>
    cases miss : firstMissingField decl rows with
    | none => simp [miss,pure,Except.pure] at last
    | some f =>
      simp only [miss] at last
      cases last
      exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.incomplete read found rfl miss⟩
  | some b => exact .inr ⟨_,.spread,last⟩

end RecordVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
