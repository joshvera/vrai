import Pipeline.Surface.Tr.Cx
import Pipeline.Surface.Tr.Whole.Records.BodyKeys
import Pipeline.Surface.Tr.Whole.Records.CacheCoherence
import Pipeline.Surface.Tr.Whole.Records.BodySpans

/-! F0019, #440. Source observations for the experimental body scan.
Only the recording checker supplies types, resolutions and definitions.
Keep request failures distinct from limits on the bodies of valid roots. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface

inductive Tag where
  | siteConflict | occurrenceDepth | recursiveLayout | staticScalar | opaqueLayout | bitWidth
  | layoutDepth | typeCheckDepth | natDepth | bodyFuel
  | unenumerableType | openEnumeration | productSize
  | mapKey | sequenceBinder | sequenceDomain | quantifierBinder | sequenceSum
  | emptySetOf | emptyLiteralType | optionStruct
  | constantShorthand | atomShorthand | nestedNatShorthand
  | bitPattern | nestedAlternative | refutableBinding
  | bitDigits | bitNot | inferredQualifiedSome
  | guardedMatch | resultTry | structPattern
  | receiverForm | foreignMethod | unclassifiedIntrinsic | choiceName | annotationScope
  | constantCycle | actionCycle | recursiveSignature
  | natChoice | natActionResult | natRecursion
  | callArity | patternReplay | literalFields
  deriving Repr, BEq

inductive Kind where
  | missingRoot | predicateSignature | missingRecord | limit (tag : Tag)
  deriving Repr, BEq

structure Problem where
  kind : Kind
  unit : Nat
  key : String
  span : Span
  detail : String
  deriving Repr

abbrev Result := Except Problem Unit

def stop {α} (c : Cx) (s : Span) (tag : Tag) (detail : String) : Except Problem α :=
  .error ⟨.limit tag, c.unit, c.key, s, detail⟩

def missing {α} (c : Cx) (s : Span) (detail : String) : Except Problem α :=
  .error ⟨.missingRecord, c.unit, c.key, s, detail⟩

def typed (c : Cx) (s : Span) := c.tyAtRec c.unit s
def resolved (c : Cx) (s : Span) := c.resAtRec c.unit s

/-- Check the same key that supplies the resolution, including the ordinary
fallback inside an instance. Path spans need not equal expression spans. -/
def resolution (c : Cx) (s : Span) : Except Problem (Option Check.Res) := do
  let owner := if c.st.monoRes.contains (c.key, c.unit, s.lo, s.hi) then some c.key else none
  if c.st.resClash.contains (owner, c.unit, s.lo, s.hi) then
    stop c s .siteConflict "conflicting name resolutions"
  return resolved c s

structure Root where
  key : String
  fn : FnItem
  unit : Nat
  site : Span

/-- The ordinary checker checks the argument list alone. Keep the result
type as an explicit obligation on each selected occurrence. -/
def BooleanAt (st : Check.St) (state : Check.Ty) (r : Root) : Prop :=
  st.callables.get? r.key = some (.fn [state] .bool)

structure RequestRoots (st : Check.St) where
  state : Check.Ty
  initial : Root
  next : Root
  tests : List { r : Root // BooleanAt st state r }

private def root (st : Check.St) (u : Nat) (e : Expr) : Except Problem Root := do
  let bad := Problem.mk .missingRoot u "" e.sp "expected a recorded callable"
  let p ← match e.k with
    | .path p | .genericPath p _ (some _) => pure p
    | _ => throw bad
  if st.resClash.contains (none, u, p.span.lo, p.span.hi) then
    throw ⟨.limit .siteConflict, u, "", p.span, "conflicting request resolutions"⟩
  let some (.fn key) := st.resAt.get? (u, p.span.lo, p.span.hi) | throw bad
  let some (f, home) := st.fnDefs.get? key | throw { bad with key }
  return ⟨key, f, home, p.span⟩

private def predicate (st : Check.St) (state : Check.Ty) (e : Expr) :
    Except Problem { r : Root // BooleanAt st state r } := do
  let r ← root st 0 e
  let bad := Problem.mk .predicateSignature 0 r.key r.site "expected fn(state) -> Bool"
  match h : st.callables.get? r.key with
  | some (.fn [arg] .bool) =>
    if eq : arg == state then return ⟨r, by rw [eq_of_beq eq] at h; exact h⟩
    throw bad
  | _ => throw bad

/-- The spec supplies behavior in its own unit. Model predicates always
resolve in unit zero. Preserve duplicates and each occurrence's path span. -/
private def recordedRoots (st : Check.St) : Except Problem (RequestRoots st) := do
  let bad := Problem.mk .missingRoot 0 st.model.name.text st.model.span "expected checked behavior"
  let some state := st.stateTy | throw bad
  let mut acts := st.model.entries
  let mut u := 0
  for entry in st.model.entries do
    if let .spec p _ := entry then
      let .ok ((spec, home), _) := (Check.findSpec p).run { st with cur := 0 } | throw bad
      acts := spec.entries
      u := home
  let getAct (name : String) := do
    let some e := (acts.findSome? fun
      | .set n v _ => if n.text == name then some v else none
      | _ => none) | throw { bad with detail := name }
    root st u e
  let initial ← getAct "init"
  let next ← getAct "next"
  let mut tests := []
  for entry in st.model.entries do
    if let .set n v _ := entry then
      if n.text == "constraints" || n.text == "invariants" then
        for e in Check.listOf v do tests := (← predicate st state e) :: tests
  return ⟨state, initial, next, tests.reverse⟩

/-- Establish that lookup keys identify occurrences before following any
of the recorded roots. No side table can attest to an absent write. -/
def roots (st : Check.St) : Except Problem (RequestRoots st) :=
  match checkSpans st with
  | .ok () =>
    if Declaration.check st then
      if Cache.check st then recordedRoots st
      else .error ⟨.limit .siteConflict, 0, "", default, "incoherent semantic cache"⟩
    else .error ⟨.limit .siteConflict, 0, "", default, "ambiguous declaration key"⟩
  | .error (.alias u (role,lo,hi)) =>
    .error ⟨.limit .siteConflict, u, "", ⟨lo,hi⟩, s!"repeated {repr role} span"⟩
  | .error (.depth u) =>
    .error ⟨.limit .occurrenceDepth, u, "", default, "occurrence walk exceeded checkDepth"⟩

theorem roots_spanInjective {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) : SpanInjective st := by
  apply (checkSpans_iff st).mp
  unfold roots at selected
  split at selected <;> simp_all

theorem roots_distinctDeclarations {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) : Declaration.Distinct st := by
  apply (Declaration.check_iff st).mp
  unfold roots at selected
  split at selected
  · split at selected <;> simp_all
  all_goals contradiction

theorem roots_state {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) : st.stateTy = some rs.state := by
  unfold roots at selected
  split at selected <;> try contradiction
  split at selected <;> try contradiction
  split at selected <;> try contradiction
  unfold recordedRoots at selected
  split at selected <;> try contradiction
  rename_i t state
  simp only [Bind.bind,Except.bind,pure,Except.pure] at selected
  repeat split at selected <;> try contradiction
  cases selected
  exact state

theorem roots_cache_check {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) : Cache.check st = true := by
  unfold roots at selected
  split at selected
  · split at selected
    · split at selected <;> simp_all
    · contradiction
  all_goals contradiction

/-- A single lookup guarantee for all semantic fields, including misses. -/
theorem roots_coherence {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) :
    ∃ ref, Cache.fresh (Cache.source st) = some ref ∧ Cache.Agrees st ref :=
  Cache.coherence (roots_cache_check selected)

/-- An active key selects exactly the declaration and signature returned
by fresh resolution. No name-based fallback is needed. -/
theorem roots_callable {st : Check.St} {rs : RequestRoots st}
    (selected : roots st = .ok rs) :
    ∃ ref, Cache.fresh (Cache.source st) = some ref ∧ ∀ k : String,
      st.fnDefs.get? k = ref.fnDefs.get? k ∧ st.callables.get? k = ref.callables.get? k := by
  obtain ⟨ref, fresh, agree⟩ := roots_coherence selected
  refine ⟨ref, fresh, fun k => ⟨?_, ?_⟩⟩
  · exact agree (Cache.table "fnDefs" Check.St.fnDefs)
      (by repeat first | apply List.Mem.head | apply List.Mem.tail) k
  · exact agree (Cache.table "callables" Check.St.callables)
      (by repeat first | apply List.Mem.head | apply List.Mem.tail) k

section Installed

variable {st : Check.St} {state : Check.Ty}

private theorem selectedBind {α β : Type} {x : Except Problem α} {k : α → Except Problem β}
    {v : β} (h : (x >>= k) = .ok v) : ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with
  | error _ => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem rootInstalled {e u r} (h : root st u e = .ok r) :
    st.fnDefs.get? r.key = some (r.fn,r.unit) := by
  unfold root at h
  split at h <;> try contradiction
  all_goals
    simp only [pure_bind] at h
    split at h
    · contradiction
    split at h
    · split at h
      · cases h; assumption
      · contradiction
    · contradiction

private theorem predicateInstalled {e p} (h : predicate st state e = .ok p) :
    st.fnDefs.get? p.val.key = some (p.val.fn,p.val.unit) := by
  unfold predicate at h
  obtain ⟨r,read,rest⟩ := selectedBind h
  split at rest
  · split at rest
    · cases rest; exact rootInstalled read
    · contradiction
  · contradiction

/-- Both loops accumulate tests in reverse order. A successful iteration
retains the property of every element already collected. -/
private theorem collectInstalled {α β : Type} {xs : List α}
    {f : α → List β → Except Problem (ForInStep (List β))} {acc out : List β}
    (P : β → Prop) (ok : forIn xs acc f = .ok out) (start : ∀ p ∈ acc, P p)
    (step : ∀ x ys z, (∀ p ∈ ys, P p) → f x ys = .ok z → ∀ p ∈ z.value, P p) :
    ∀ p ∈ out, P p := by
  induction xs generalizing acc with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨z,h,rest⟩ := selectedBind ok
    have better := step x acc z start h
    cases z with
    | done b => cases rest; exact better
    | yield b => exact ih rest better

/-- Each selected occurrence carries the actual declaration and home.
The spec can change the action unit. Tests still come from the model. -/
theorem roots_installed {rs : RequestRoots st} (selected : roots st = .ok rs) :
    st.fnDefs.get? rs.initial.key = some (rs.initial.fn,rs.initial.unit) ∧
    st.fnDefs.get? rs.next.key = some (rs.next.fn,rs.next.unit) ∧
    ∀ p ∈ rs.tests, st.fnDefs.get? p.val.key = some (p.val.fn,p.val.unit) := by
  have ok : recordedRoots st = .ok rs := by
    unfold roots at selected
    repeat' first | assumption | contradiction | split at selected
  unfold recordedRoots at ok
  split at ok <;> try contradiction
  obtain ⟨acts,_,a⟩ := selectedBind ok
  obtain ⟨init,first,b⟩ := selectedBind a
  obtain ⟨next,second,c⟩ := selectedBind b
  obtain ⟨tests,loop,last⟩ := selectedBind c
  cases last
  dsimp only at first second
  refine ⟨?_,?_,?_⟩
  · split at first <;> first | exact rootInstalled first | contradiction
  · split at second <;> first | exact rootInstalled second | contradiction
  · intro p mem
    have good := List.mem_reverse.mp mem
    refine collectInstalled (fun q => st.fnDefs.get? q.val.key = some (q.val.fn,q.val.unit))
      loop (by simp) ?_ p good
    intro entry acc out old run
    split at run
    · split at run
      · obtain ⟨ys,inner,done⟩ := selectedBind run
        cases done
        refine collectInstalled _ inner old ?_
        intro e prev z known h
        obtain ⟨q,read,last⟩ := selectedBind h
        cases last
        exact List.forall_mem_cons.mpr ⟨predicateInstalled read,known⟩
      · cases run; exact old
    · cases run; exact old

end Installed

def ctors (c : Cx) : Check.Ty → List Check.Ctor
  | .option t => [⟨"None", []⟩, ⟨"Some", [⟨"0", t⟩]⟩]
  | .def_ i => match c.st.types[i]? with
    | some { kind := .variant cs, .. } => cs
    | _ => []
  | _ => []

/-- A missing declaration is distinct from a nullary constructor. -/
def constructorFields (c : Cx) (t : Check.Ty) (p : Path) : Option (List Check.Field) :=
  (c.lookupCtor t p).map (·.2.2)

def fields (c : Cx) (t : Check.Ty) (p : Path) : Except Problem (List Check.Field) := do
  if let .def_ i := t then
    if let some { kind := .struct fs, .. } := c.st.types[i]? then return fs
  let some (_,fs) := c.literalCtor t (← resolution c p.span)
    | missing c p.span "variant constructor"
  return fs

/-- Diagnose a failed source layout separately from the 400-level
generated range check. Include the type declaration path in cycles. -/
def explainLayout (c : Cx) (s : Span) : Nat → List Nat → Check.Ty → Result
  | 0, _, _ => stop c s .layoutDepth "layout depth 1000"
  | n+1, seen, t => do
    let go := explainLayout c s n seen
    match t with
    | .def_ i =>
      if c.st.opaqueTys.contains i then return
      if seen.contains i then stop c s .recursiveLayout s!"type {i} in {seen}"
      let some d := c.st.types[i]? | missing c s "type definition"
      let visit := explainLayout c s n (i :: seen)
      match d.kind with
      | .abstract => stop c s .opaqueLayout d.name
      | .struct fs => for f in fs do visit f.ty
      | .variant cs => for k in cs do for f in k.fields do visit f.ty
      | .atoms _ => pure ()
    | .tuple ts => ts.forM go
    | .option a | .set a | .seq a => go a
    | .map a b => go a; go b
    | .rational | .float _ | .str | .char => stop c s .staticScalar "static scalar"
    | .bv _ w => unless [8,16,32,64].contains w do stop c s .bitWidth (toString w)
    | .bool | .nat | .int | .range .. => pure ()

def layout (c : Cx) (s : Span) (t : Check.Ty) : Result := do
  if (Front.lay c.st Front.layDepth t).isNone then
    explainLayout c s Front.layDepth [] t
    stop c s .layoutDepth "layout field or constructor list exceeds 1000"

def conversion (c : Cx) (s : Span) : Nat → Check.Ty → Check.Ty → Result
  | 0, _, _ => stop c s .natDepth "nested Nat comparison depth 64"
  | n+1, a, b => do
    if a == b then return
    match a, b with
    | .set x, .set y | .option x, .option y | .map _ x, .map _ y => conversion c s n x y
    | .tuple xs, .tuple ys => for (x,y) in xs.zip ys do conversion c s n x y
    | _, _ => pure ()

/-- Each lookup falls back independently. A specialized resolution at
this span does not imply a specialized type, coercion or pattern. -/
def typeSite (c : Cx) (s : Span) (table : Check.TypeSite) : Result := do
  let k := (c.key, c.unit, s.lo, s.hi)
  let specific := match table with
    | .expression => c.st.monoTy.contains k
    | .pattern => c.st.monoPat.contains k
    | .coercion => c.st.monoWant.contains k
  let owner := if specific then some c.key else none
  if c.st.typeClash.contains (table, owner, c.unit, s.lo, s.hi) then
    stop c s .siteConflict "conflicting checker types"

def site (c : Cx) (s : Span) : Result := do
  typeSite c s .expression
  typeSite c s .coercion
  if c.st.monoClash.contains (c.key, c.unit, s.lo, s.hi) then
    stop c s .siteConflict "conflicting instance writes"
  if let some t := typed c s then
    layout c s t
    if let some w := c.wantAtRec c.unit s then
      -- Recorded conversions use natMeet even when the destination contains no Nat.
      if w != .nat then conversion c s 64 t w

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
