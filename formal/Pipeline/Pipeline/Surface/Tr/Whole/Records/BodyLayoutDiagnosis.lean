import Pipeline.Surface.Tr.Whole.Records.BodyLayoutDepth

/-! F0019, #440. Explain a failed state layout from source types and
declarations. Keep a missing declaration distinct from a language limit.
The stack contains only the nominal ancestors of the current type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open Front (CTy)
open BodyLimits (Kind Problem explainLayout)

structure LayoutLimits where
  depth : Nat := Front.layDepth
  checks : Nat := 400
  widths : List Nat := [8,16,32,64]

/-- The nominal stack is local to each branch. In particular two fields
of the same type do not constitute a cycle. -/
inductive Fault (st : Check.St) (widths : List Nat) :
    Nat → List Nat → CTy → Kind → Prop where
  | depth : Fault st widths 0 seen t (.limit .layoutDepth)
  | cycle (visible : st.opaqueTys.contains i = false) (ancestor : i ∈ seen) :
      Fault st widths (n+1) seen (.def_ i) (.limit .recursiveLayout)
  | absent (visible : st.opaqueTys.contains i = false) (fresh : i ∉ seen)
      (missing : st.types[i]? = none) :
      Fault st widths (n+1) seen (.def_ i) .missingRecord
  | abstract (visible : st.opaqueTys.contains i = false) (fresh : i ∉ seen)
      (decl : st.types[i]? = some ⟨name,.abstract⟩) :
      Fault st widths (n+1) seen (.def_ i) (.limit .opaqueLayout)
  | field (visible : st.opaqueTys.contains i = false) (fresh : i ∉ seen)
      (decl : st.types[i]? = some ⟨name,.struct fs⟩) (member : f ∈ fs)
      (child : Fault st widths n (i :: seen) f.ty k) : Fault st widths (n+1) seen (.def_ i) k
  | payload (visible : st.opaqueTys.contains i = false) (fresh : i ∉ seen)
      (decl : st.types[i]? = some ⟨name,.variant cs⟩) (row : a ∈ cs) (member : f ∈ a.fields)
      (child : Fault st widths n (i :: seen) f.ty k) : Fault st widths (n+1) seen (.def_ i) k
  | tuple (member : t ∈ ts) (child : Fault st widths n seen t k) :
      Fault st widths (n+1) seen (.tuple ts) k
  | option (child : Fault st widths n seen t k) : Fault st widths (n+1) seen (.option t) k
  | set (child : Fault st widths n seen t k) : Fault st widths (n+1) seen (.set t) k
  | seq (child : Fault st widths n seen t k) : Fault st widths (n+1) seen (.seq t) k
  | key (child : Fault st widths n seen a k) : Fault st widths (n+1) seen (.map a b) k
  | value (child : Fault st widths n seen b k) : Fault st widths (n+1) seen (.map a b) k
  | rational : Fault st widths (n+1) seen .rational (.limit .staticScalar)
  | float : Fault st widths (n+1) seen (.float w) (.limit .staticScalar)
  | char : Fault st widths (n+1) seen .char (.limit .staticScalar)
  | str : Fault st widths (n+1) seen .str (.limit .staticScalar)
  | width (unsupported : w ∉ widths) : Fault st widths (n+1) seen (.bv b w) (.limit .bitWidth)

/-- Neither alternative uses a translator run or a scanner result. -/
def Diagnosis (st : Check.St) (t : CTy) (kind : Kind) (limits : LayoutLimits := {}) : Prop :=
  Fault st limits.widths limits.depth [] t kind ∨
    kind = .limit .layoutDepth ∧ Exhausted st limits.depth (.type t)

variable {c : Cx} {s : Span} {p : Problem} {n : Nat} {seen : List Nat} {t : CTy}

structure Located (c : Cx) (s : Span) (p : Problem) : Prop where
  unit : p.unit = c.unit
  owner : p.key = c.key
  site : p.span = s

private theorem walkFailure (bad : explainLayout c s n seen t = .error p) :
    Located c s p ∧ Fault c.st [8,16,32,64] n seen t p.kind := by
  induction n generalizing seen t with
  | zero => rw [explainLayout] at bad; cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.depth⟩
  | succ n ih =>
    cases t <;> rw [explainLayout] at bad <;> try contradiction
    case rational => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.rational⟩
    case float => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.float⟩
    case str => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.str⟩
    case char => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.char⟩
    case bv =>
      split at bad
      · contradiction
      · rename_i unsupported
        cases bad
        exact ⟨⟨rfl,rfl,rfl⟩,.width (by simpa using unsupported)⟩
    case option => exact (ih bad).imp_right Fault.option
    case set => exact (ih bad).imp_right Fault.set
    case seq => exact (ih bad).imp_right Fault.seq
    case map =>
      rcases failedBind bad with first | ⟨_,_,second⟩
      · exact (ih first).imp_right Fault.key
      · exact (ih second).imp_right Fault.value
    case tuple =>
      obtain ⟨_,member,child⟩ := failedList bad
      exact (ih child).imp_right (.tuple member)
    case def_ i =>
      cases visible : c.st.opaqueTys.contains i with
      | true => rw [visible] at bad; contradiction
      | false =>
        simp only [visible,Bool.false_eq_true,↓reduceIte] at bad
        cases cycle : seen.contains i with
        | true =>
          rw [cycle] at bad
          cases bad
          exact ⟨⟨rfl,rfl,rfl⟩,.cycle visible (by simpa using cycle)⟩
        | false =>
          have fresh : i ∉ seen := by simpa using cycle
          simp only [cycle,Bool.false_eq_true,↓reduceIte] at bad
          cases decl : c.st.types[i]? with
          | none =>
            rw [decl] at bad
            cases bad
            exact ⟨⟨rfl,rfl,rfl⟩,.absent visible fresh decl⟩
          | some info =>
            obtain ⟨name,kind⟩ := info
            rw [decl] at bad
            cases kind with
            | atoms => contradiction
            | abstract =>
              cases bad
              exact ⟨⟨rfl,rfl,rfl⟩,.abstract visible fresh decl⟩
            | struct fs =>
              rcases failedBind bad with loop | ⟨_,_,done⟩
              · obtain ⟨f,member,child⟩ := failedEach (f := fun f : Check.Field =>
                  explainLayout c s n (i :: seen) f.ty) loop
                exact (ih child).imp_right (.field visible fresh decl member)
              contradiction
            | variant cs =>
              rcases failedBind bad with loop | ⟨_,_,done⟩
              · obtain ⟨a,row,fields⟩ := failedEach (f := fun a : Check.Ctor =>
                  forIn a.fields PUnit.unit fun f _ => do
                    explainLayout c s n (i :: seen) f.ty
                    pure (.yield PUnit.unit)) loop
                obtain ⟨f,member,child⟩ := failedEach (f := fun f : Check.Field =>
                  explainLayout c s n (i :: seen) f.ty) fields
                exact (ih child).imp_right (.payload visible fresh decl row member)
              contradiction

theorem layoutFailure (bad : BodyLimits.layout c s t = .error p) :
    Located c s p ∧ Diagnosis c.st t p.kind := by
  unfold BodyLimits.layout at bad
  cases shape : Front.lay c.st Front.layDepth t with
  | some τ => rw [shape] at bad; contradiction
  | none =>
    simp only [shape,Option.isNone_none,↓reduceIte] at bad
    rcases failedBind bad with first | ⟨u,walk,last⟩
    · exact (walkFailure first).imp_right Or.inl
    cases u
    cases last
    exact ⟨⟨rfl,rfl,rfl⟩,.inr ⟨rfl,exhaustedOfWalk walk shape⟩⟩

/-- A request failure cannot arise while traversing the state type. -/
theorem Diagnosis.kinds {st : Check.St} {limits : LayoutLimits} {kind : Kind}
    (h : Diagnosis st t kind limits) :
    kind = .missingRecord ∨ ∃ tag, kind = .limit tag ∧
      tag ∈ [BodyLimits.Tag.layoutDepth,.staticScalar,.opaqueLayout,.bitWidth,.recursiveLayout] := by
  rcases h with h | ⟨rfl,_⟩
  · generalize limits.depth = n at h
    generalize ([] : List Nat) = seen at h
    induction h <;> first | assumption | simp
  · simp

open BodyLimits (ScanCx RequestRoots stateScope boundVisit bounds)

/-- Positive limit evidence needs only the source recording. -/
inductive StateLimit (a : ScanCx) (t : CTy) (limits : LayoutLimits) : BodyLimits.Tag → Prop where
  | shape (why : Diagnosis a.st t (.limit tag) limits) : StateLimit a t limits tag
  | generated (path : Path a limits.checks t 0 u) : StateLimit a t limits .typeCheckDepth

/-- Separate the failures still needing proof. No constructor of
StateLimit classifies an absent recording as an accepted refusal. -/
inductive Outstanding (a : ScanCx) (site : Span) (t : CTy) (p : Problem) : Prop where
  | declaration (whereAt : Located a site p) (missing : p.kind = .missingRecord)
      (why : Diagnosis a.st t .missingRecord)
  | bound (whereAt : Located a site p) (missing : p.kind = .missingRecord)
      (path : Path a 400 t (k+1) (.range lo hi)) (side : key ∈ [lo,hi])
      (absent : a.st.boundExprs.get? key = none)
  | expression (path : Path a 400 t (k+1) (.range lo hi)) (side : key ∈ [lo,hi])
      (found : a.st.boundExprs.get? key = some (e,u,adjust))
      (failure : boundVisit (endpoint a key u) (1000-2) e = .error p)
  | bodies (shape : ∃ S, Front.lay a.st Front.layDepth t = some S)
      (scanned : bounds boundVisit a site 400 t = .ok ())

def StateCases {st : Check.St} (rs : RequestRoots st) (p : Problem) : Prop :=
  let a := stateScope st rs.initial.unit
  let site := rs.initial.site
  (Located a site p ∧ ∃ tag, p.kind = .limit tag ∧ StateLimit a rs.state {} tag) ∨
    Outstanding a site rs.state p

theorem classify {st : Check.St} {rs : RequestRoots st} (selected : BodyLimits.roots st = .ok rs)
    (bad : BodyLimits.scan st = .error p) : StateCases rs p := by
  rcases scanFailure selected bad with ⟨_,failed⟩ | ⟨shape,failed | ok⟩
  · obtain ⟨loc,why⟩ := layoutFailure failed
    rcases why.kinds with missing | ⟨tag,eq,_⟩
    · rw [missing] at why
      exact .inr (.declaration loc missing why)
    · rw [eq] at why
      exact .inl ⟨loc,tag,eq,.shape why⟩
  · cases failed with
    | exhausted path eq =>
      subst p
      exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.generated path⟩
    | absent path side absent eq =>
      subst p
      exact .inr (.bound ⟨rfl,rfl,rfl⟩ rfl path side absent)
    | expression path side found failure => exact .inr (.expression path side found failure)
  · exact .inr (.bodies shape ok)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
