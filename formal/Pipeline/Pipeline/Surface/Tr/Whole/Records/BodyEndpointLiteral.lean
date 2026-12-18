import Pipeline.Surface.Tr.Whole.Records.BodyEndpointPattern

/-! F0019, #440. A literal in a computed bound may be checked before
all nominal rows are filled. Follow the actual declaration and the
constructor resolution separately. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory RecordVisit
open BodyLimits (ScanCx typed fields resolved roots)
open BodyStmt.Guard (variants)

variable {g : Graph} {m : String} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}
  {b z a : Check.St} {t : Check.Ty} {i : Nat} {s : Span} {row : Check.Ctor}

theorem recordedLiteral (hit : (BodyLimits.ctors c t)[i]? = some row) :
    RecordVisit.direct c t = none ∧ c.literalCtor t (some (.ctor t i)) = some (i,row.fields) := by
  cases t <;> try contradiction
  case option =>
    simp only [BodyLimits.ctors] at hit
    refine ⟨rfl,?_⟩
    simp only [Cx.literalCtor,BodyStmt.Guard.ctorInfo,variants,BodyStmt.Guard.rows,
      List.getElem?_map,hit,beq_self_eq_true]
    rfl
  case def_ id =>
    simp only [BodyLimits.ctors] at hit
    split at hit
    · rename_i cs slot
      refine ⟨by rw [RecordVisit.direct,slot],?_⟩
      simp only [Cx.literalCtor,Cx.ctorInfo,slot,pure,Except.pure,List.getElem?_map,hit,beq_self_eq_true]
      rfl
    contradiction

/-- A supplied field can occur only at an index which already existed
at the instant the checker read the constructor payload. -/
theorem EndpointRegion.payloadField {r : Row}
    (reg : EndpointRegion c c.st b z) (later : Pass.Tables a z)
    (selected : roots c.st = .ok rs) (good : Index.Good (Index.extent a) t)
    (hit : Has (((variants a t).getD [])[i]!.fields) r) :
    ∃ k, (BodyLimits.ctors c t)[i]? = some k ∧ Has k.fields r := by
  cases decl : variants a t with
  | none =>
    obtain ⟨_,found⟩ := hit
    rw [decl] at found
    contradiction
  | some cs =>
    rw [decl,Option.getD_some,getElem!_def] at hit
    cases pos : cs[i]? with
    | none =>
      rw [pos] at hit
      obtain ⟨_,found⟩ := hit
      contradiction
    | some k =>
      rw [pos] at hit
      refine ⟨k,?_,hit⟩
      cases t <;> try contradiction
      case option =>
        simp only [variants] at decl
        cases decl
        exact pos
      obtain ⟨_,_,_,_,_,_,_,writer,slot,atRow⟩ := reg.localRow later good decl pos
      exact writer.localConstructor selected slot atRow

/-- The one record lookup for which there is no supplied field or tag
to carry forward. Keep the exact empty row, not just its nominal ID. -/
def EmptyForward (c : ScanCx) (s : Span) (kind : ExprKind) :=
  ∃ p ts base id name b z, kind = .struct p ts [] base ∧ typed c s = some (.def_ id) ∧
    EndpointRegion c c.st b z ∧ z.types[id]? = some ⟨name,.struct []⟩ ∧
    RecordVisit.direct c (.def_ id) = none

variable {p : _root_.Surface.Path} {ts : List TypeExpr} {rows : List Row} {base : Option Expr}

theorem EndpointValue.literalRows
    (seen : EndpointValue c c.st (.mk (.struct p ts rows base) s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (ok : BodyLimits.site c s = .ok ()) (read : typed c s = some t) :
    EmptyForward c s (.struct p ts rows base) ∨
      (∃ fs, RecordVisit.direct c t = some fs ∧ ∀ r ∈ rows, Has fs r) ∨
      (RecordVisit.direct c t = none ∧ ∀ _ : BodyLimits.Failure.resolutionClash c p.span = false,
        ∃ i fs, c.literalCtor t (resolved c p.span) = some (i,fs) ∧ ∀ r ∈ rows, Has fs r) := by
  obtain ⟨d,b,w,z,run,good,reg⟩ := seen
  obtain ⟨v,a,body,eff⟩ := run.body
  obtain ⟨plain,fs,all,source⟩ := RecordVisit.observed (c := {c with st := z})
    reg.valid good body eff.toTables
  have eq : t = v.ty := by
    rcases reg.agreement run hc ok body with same | ⟨narrow,_⟩
    · exact Option.some.inj (read.symm.trans same)
    rcases source with directHit | ⟨i,_,_,_,tag,_,_,_⟩
    · generalize v.ty = t0 at directHit narrow
      cases t0 <;> contradiction
    generalize v.ty = t0 at tag narrow
    cases tag with
    | globalIndex => contradiction
    | localIndex decl _ => cases t0 <;> contradiction
  subst t
  rcases source with directHit | ⟨i,_,note,a',tag,valid,post,rfl⟩
  · cases v with
    | mk ty plain lit neg =>
      cases ty <;> try contradiction
      rename_i id
      simp only [RecordVisit.direct] at directHit
      split at directHit
      · rename_i name fs' slot
        cases directHit
        cases rows with
        | cons r rest =>
          exact .inr (.inl ⟨_,reg.suppliedField (Pass.Tables.refl _) selected slot (all r (.head _)),all⟩)
        | nil =>
          cases h : RecordVisit.direct c (.def_ id) with
          | some => exact .inr (.inl ⟨_,rfl,by simp⟩)
          | none =>
            cases fs with
            | nil => exact .inl ⟨_,_,_,_,_,_,_,rfl,read,reg,slot,h⟩
            | cons =>
              obtain ⟨_,_,_,_,_,_,writer,suffix⟩ := reg.exit
              have ordered := Pass.ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)
              rw [RecordVisit.direct,writer.populated ordered (suffix.toTables.slot slot) rfl] at h
              contradiction
      contradiction
  have localTag := ConstructorHistory.knownTag tag
  obtain ⟨_,_,_,_,_,_,writer,suffix⟩ := reg.exit
  have ordered := Pass.ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)
  have later := post.trans suffix.toTables
  have pub := writer.published
  rw [later.globals] at pub
  obtain ⟨k,found⟩ := ConstructorHistory.Known.row hc selected
    (localTag.keep (fun slot => writer.populated ordered (later.slot slot) rfl) pub)
  obtain ⟨variant,hit⟩ := recordedLiteral found
  refine .inr (.inr ⟨variant,?_⟩)
  intro clean
  refine ⟨i,k.fields,by rwa [reg.nameRead run body hc clean note],?_⟩
  intro r mem
  obtain ⟨_,atRow,has⟩ := reg.payloadField post selected valid (all r mem)
  cases Option.some.inj (found.symm.trans atRow)
  exact has

/-- A declaration gap cannot be a missing supplied field or a missing
constructor. It would have to lose a whole empty struct reservation. -/
theorem EndpointValue.recordMissing {kind}
    (seen : EndpointValue c c.st (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (ok : BodyLimits.site c s = .ok ()) (miss : DeclarationGap c s kind) :
    EmptyForward c s kind := by
  cases miss with
  | lookup read issue =>
    cases issue with
    | absent empty clean lost =>
      rcases seen.literalRows hc selected ok read with prior | ⟨_,hit,_⟩ | ⟨_,present⟩
      · exact prior
      · rw [empty] at hit; contradiction
      obtain ⟨_,_,hit,_⟩ := present clean
      exact nomatch hit.symm.trans lost
  | field read found mem lost =>
    rw [fieldsRun,PathVisit.resolutionRun] at found
    rcases seen.literalRows hc selected ok read with prior | ⟨_,hit,all⟩ | ⟨absent,present⟩
    · exact prior
    · rw [hit] at found
      cases found
      obtain ⟨_,eq⟩ := all _ mem
      exact nomatch eq.symm.trans lost
    simp only [absent] at found
    split at found
    · contradiction
    rename_i clean
    obtain ⟨_,_,hit,all⟩ := present (Bool.eq_false_iff.mpr clean)
    simp only [Bind.bind,Except.bind,hit] at found
    cases found
    obtain ⟨_,eq⟩ := all _ mem
    exact nomatch eq.symm.trans lost

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
