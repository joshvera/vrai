import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardFields

/-! F0019, #440. Constructor lookup equations at the actual pattern
prefixes of an action guard. No equation mentions a match result,
a target variable, the target environment or a translated child. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Front (CTy lay layDepth)

namespace Guard
variable {Φ : FnTyEnv} {a c : Cx} {b u m z : St} {n d i j : Nat}
  {x : Var} {ξ τ : Ty} {t : CTy} {p : Pattern} {s : Span}
  {ts pts : List Ty} {fs : List Check.Field} {ps : List Pattern}
  {qs : List (Pattern × CTy)} {rs : List (Nat × Pattern × CTy)}

abbrev Named := List (Ident × Option Pattern)

def shorthand (f : Ident) (p : Option Pattern) :=
  p.getD (.mk (.path ⟨[f],f.span⟩) f.span)

def namedSites (fs : List Check.Field) (xs : Named) : List (Pattern × CTy) :=
  xs.filterMap fun (x,v) => do
    let f ← fs.find? (·.name == x.text)
    return (shorthand x v,f.ty)

/-- Earlier siblings supply the actual state for the next lookup. -/
def Each (d : Nat) (P : St → Pattern → CTy → Prop) : St → List (Pattern × CTy) → Prop
  | _, [] => True
  | b, (p,t) :: qs => P b p t ∧ ∀ pat m,
      (Check.patternAt d p t none).run b = .ok (pat,m) → Each d P m qs

structure Lexical (b m : St) : Prop where
  owner : m.within = b.within
  unit : m.cur = b.cur
  record : m.record = b.record
  receiver : m.body.hasSelf = b.body.hasSelf
  selfTy : m.body.selfTy = b.body.selfTy
  locals : m.body.scopes = b.body.scopes

def CtorRead (a : Cx) (d : Nat) (b : St) (path : _root_.Surface.Path) (t : CTy)
    (children : St → List Check.Field → Prop) : Prop :=
  ∀ {i m cs u}, (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),m) →
    (Check.variantCtors t).run m = .ok (cs,u) →
    let fs := ((cs.getD [])[i]!).fields
    Lexical b u ∧ Table a t path i fs ∧ children u fs

def bare (d : Nat) (path : _root_.Surface.Path) (t : CTy) : M (Option (CTy × Nat)) := do
  if (← Check.variantCtors t).isSome then
    tryCatch (Check.resolveCtorAt d path (some t)) (fun _ => pure none)
  else pure none

/-- The final constructor table must agree with the prefix lookup at
the checked type. A miss on a short path is a source binding. -/
def Lookups (a : Cx) : Nat → St → Pattern → CTy → Prop
  | 0, _, _, _ => True
  | d+1, b, .mk kind _, t =>
    match kind with
    | .path path =>
      (∀ {m}, path.segments.length ≤ 1 → (bare d path t).run b = .ok (none,m) →
        Lexical b m ∧ ctorOf a t path = .ok none) ∧
      (∀ {i m cs u}, (bare d path t).run b = .ok (some (t,i),m) →
        (Check.variantCtors t).run m = .ok (cs,u) →
        Lexical b u ∧ Table a t path i ((cs.getD [])[i]!).fields)
    | .tuple ps => ∀ cs, t = .tuple cs → Each d (Lookups a d) b (ps.zip cs)
    | .positional path ps => CtorRead a d b path t fun u fs =>
      Each d (Lookups a d) u (ps.zip (fs.map (·.ty)))
    | .named path xs _ => (Check.structFields t).run b = .ok (none,b) ∧
      CtorRead a d b path t fun u fs =>
      Each d (Lookups a d) u (namedSites fs xs)
    | _ => True

theorem Lexical.frame {Δ} (h : Lexical b u) (f : Frame b Δ c) : Frame u Δ c := by
  refine ⟨h.unit.trans f.unit,h.owner.trans f.owner,f.active,h.record.trans f.recording,?_,?_⟩
  · rw [h.receiver,h.selfTy]; exact f.scope.receiver
  · rw [h.locals]; exact f.scope.visible

theorem Lexical.under (h : Lexical b u) (outer : Ambient) :
    Lexical (Guard.under outer b) (Guard.under outer u) :=
  ⟨h.owner,h.unit,h.record,h.receiver,h.selfTy,by simp only [Guard.under,h.locals]⟩

theorem Valid.before {r : PRes Φ} (h : Valid x ξ u z c r) (same : Lexical b u) :
    Valid x ξ b z c r :=
  ⟨⟨h.state,h.unit,h.keep,fun outer {_} f => h.postAt outer ((same.under outer).frame f)⟩,h.trivial,h.test,h.ready⟩

def Induction (a : Cx) (d : Nat) : Prop :=
  ∀ {b p t pat z}, (Check.patternAt d p t none).run b = .ok (pat,z) →
    Lookups a d b p t → Translates a b p t z

def indexed (qs : List (Pattern × CTy)) (i : Nat := 0) : List (Nat × Pattern × CTy) :=
  (qs.zipIdx i).map fun ((q,t),j) => (j,q,t)

def checkList (d : Nat) (qs : List (Pattern × CTy)) :=
  qs.mapM fun (p,t) => Check.patternAt d p t none

theorem ordered {pats} (ih : Induction a d) (checks : (checkList d qs).run b = .ok (pats,z))
    (sites : Each d (Lookups a d) b qs)
    (layouts : ∀ (j : Nat) q t, qs[j]? = some (q,t) →
      ∃ σ, ts[i+j]? = some σ ∧ lay a.st layDepth t = some σ) :
    Fields a ts b qs (indexed qs i) z := by
  unfold checkList at checks
  induction qs generalizing i b pats with
  | nil => cases checks; exact .nil
  | cons pair qs more =>
    obtain ⟨p,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    rw [Each] at sites
    obtain ⟨σ,found,layout⟩ := layouts 0 p t rfl
    refine Fields.cons found layout (ih head sites.1) (more (i := i+1) tail (sites.2 pat m head) ?_)
    intro j q u hit
    rw [show i+1+j = i+(j+1) by omega]
    exact layouts (j+1) q u hit

theorem zipLayouts {cs : List CTy} (h : Layouts a cs ts) (ps : List Pattern) :
    ∀ (j : Nat) q t, (ps.zip cs)[j]? = some (q,t) →
      ∃ σ, ts[0+j]? = some σ ∧ lay a.st layDepth t = some σ := by
  intro j q t hit
  rw [Nat.zero_add]
  apply h
  exact (List.getElem?_zip_eq_some.mp hit).2

theorem positionalChecks (d : Nat) (ps : List Pattern) (fs : List Check.Field) :
    ((ps.zip fs).mapM fun (p,f) => Check.patternAt d p f.ty none) =
      checkList d (ps.zip (fs.map (·.ty))) := by
  unfold checkList
  induction ps generalizing fs with
  | nil => rfl
  | cons p ps more =>
    cases fs with
    | nil => rfl
    | cons f fs => simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons,more]

def positionalArgs (ps : List Pattern) (i : Nat := 0) : Subs :=
  (ps.zipIdx i).map fun (q,j) => (j,q)

theorem positionalOrder {xs : List Check.Field} (len : ps.length = xs.length)
    (items : ∀ (j : Nat) f, xs[j]? = some f → fs[i+j]? = some f) :
    projected fs (positionalArgs ps i) = indexed (ps.zip (xs.map (·.ty))) i := by
  induction ps generalizing i xs with
  | nil => rfl
  | cons p ps more =>
    cases xs with
    | nil => contradiction
    | cons f xs =>
      have hit : fs[i]? = some f := items 0 f rfl
      have tail := more (i := i+1) (xs := xs) (Nat.succ.inj len) (fun j g get => by
        rw [show i+1+j = i+(j+1) by omega]; exact items (j+1) g get)
      unfold projected positionalArgs indexed at *
      simp only [List.zipIdx_cons,List.map_cons,List.zip_cons_cons]
      rw [tail]
      simp [List.getD,hit]

theorem fieldFound {name : String} (index : fs.findIdx? (·.name == name) = some i) :
    ∃ f, fs.zipIdx.find? (·.1.name == name) = some (f,i) ∧ fs.find? (·.name == name) = some f ∧
      fs[i]? = some f ∧ fs[i]! = f ∧ fs.getD i default = f := by
  rw [List.findIdx?_eq_fst_find?_zipIdx] at index
  obtain ⟨⟨f,j⟩,found,rfl⟩ := Option.map_eq_some_iff.mp index
  have hit : fs[j]? = some f := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  have read := congrArg (Option.map Prod.fst) found
  have direct : fs.find? (·.name == name) = some f := by
    have eq : fs.zipIdx.map Prod.fst = fs := by simp
    calc
      _ = (fs.zipIdx.map Prod.fst).find? (·.name == name) := by rw [eq]
      _ = _ := by rw [List.find?_map]; exact read
  exact ⟨_,found,direct,hit,by simp [getElem!_def,hit],by simp [List.getD,hit]⟩

def namedArgs (fs : List Check.Field) (xs : Named) : E Subs :=
  xs.mapM fun (f,q) => do
    let some (_,j) := fs.zipIdx.find? (·.1.name == f.text)
      | throw s!"translator: pattern: no field {f.text}"
    pure (j,shorthand f q)

abbrev Slots := Array (Option Check.IPat)

def visitNamed (d : Nat) (k : Check.Ctor) (pair : Ident × Option Pattern) (acc : Slots) :
    M (ForInStep Slots) := do
  let (f,sub) := pair
  let some j := k.fields.findIdx? (·.name == f.text)
    | Check.err f.span s!"{k.name} has no field {f.text}"
  if acc[j]!.isSome then Check.err f.span s!"field {f.text} is matched twice"
  let ft := k.fields[j]!.ty
  let sp ← match sub with
    | some q => Check.patternAt d q ft none
    | none => Check.patternAt d (.mk (.path ⟨[f],f.span⟩) f.span) ft none
  return .yield (acc.set! j (some sp))

theorem namedOrder {k : Check.Ctor} {xs : Named} {acc last : Slots}
    (ih : Induction a d) (checks : (forIn xs acc (visitNamed d k)).run b = .ok (last,z))
    (sites : Each d (Lookups a d) b (namedSites k.fields xs))
    (layouts : Layouts a (k.fields.map (·.ty)) ts) :
    ∃ subs, namedArgs k.fields xs = .ok subs ∧
      Fields a ts b (namedSites k.fields xs) (projected k.fields subs) z := by
  induction xs generalizing b acc with
  | nil => cases checks; exact ⟨[],rfl,.nil⟩
  | cons pair xs more =>
    obtain ⟨f,q⟩ := pair
    rw [List.forIn_cons] at checks
    obtain ⟨step,u,head,tail⟩ := bindRun checks
    unfold visitNamed at head
    dsimp only at head
    split at head
    · rename_i j index
      obtain ⟨field,found,direct,hit,read,get⟩ := fieldFound index
      split at head
      · contradiction
      simp only [read] at head
      have lifted : (do
          let sp ← Check.patternAt d (shorthand f q) field.ty none
          pure (ForInStep.yield (acc.set! j (some sp)))).run b = .ok (step,u) := by
        cases q <;> exact head
      obtain ⟨pat,m,checked,done⟩ := bindRun lifted
      cases done
      have names : namedSites k.fields ((f,q)::xs) =
          (shorthand f q,field.ty) :: namedSites k.fields xs := by
        simp [namedSites,direct]
      rw [names,Each] at sites
      obtain ⟨subs,ok,children⟩ := more tail (sites.2 pat _ checked)
      obtain ⟨σ,atIndex,layout⟩ := layouts j field.ty (by simp [hit])
      refine ⟨(j,shorthand f q)::subs,?_,?_⟩
      · unfold namedArgs at *
        rw [List.mapM_cons,ok]
        simp only [found,Bind.bind,Except.bind,pure,Except.pure]
      · rw [names]
        unfold projected
        simp only [List.map_cons,get]
        exact .cons atIndex layout (ih checked sites.1) children
    · contradiction

end Guard

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
