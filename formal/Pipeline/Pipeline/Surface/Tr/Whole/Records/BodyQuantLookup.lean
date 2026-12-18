import Pipeline.Surface.Tr.Whole.Records.BodyPatternTrail
import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Whole.Records.BodyDomainSize

/-! F0019, #440. A pattern read uses the table selected at the final
visit. Ordinary writes overwrite, specialized writes keep the first
value, and a disagreement in either table leaves a sticky conflict. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface
open _root_.Surface.Check (St)
open BodyLimits

variable {s m z : St} {c : Cx} {sp : Span} {t : Check.Ty}

local instance : LawfulBEq Check.TypeSite where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro a b; cases a <;> cases b <;> intro h <;> first | rfl | contradiction

private abbrev Site := Nat × Nat × Nat

private def stored (s : St) (owner : Option String) (k : Site) :=
  match owner with
  | none => s.patTy.get? k
  | some f => s.monoPat.get? (f,k)

private def seen (s : St) (owner : Option String) (k : Site) (t : Check.Ty) : Prop :=
  ∃ v, stored s owner k = some v ∧
    (v = t ∨ s.typeClash.contains (.pattern,owner,k) = true)

private theorem keepClash {p : Span} {a : Check.Ty} {o : Option String} {key}
    (h : s.typeClash.contains key = true) :
    (s.afterType .pattern o p a).contains key = true := by
  cases o <;> simp only [St.afterType] <;> split <;>
    simp only [Std.HashSet.contains_insert,h,Bool.or_true]

private theorem noteSeen {p : Span} {a : Check.Ty} {o : Option String} {k : Site}
    (run : (Check.notePat p a).run s = .ok ((),z)) (h : seen s o k t) :
    seen z o k t := by
  unfold Check.notePat at run
  cases flag : s.record <;>
    simp only [StateT.run_bind,StateT.run_get,pure_bind,flag,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte] at run
  · cases run; exact h
  split at run
  · split at run
    · rename_i f owner
      cases run
      obtain ⟨v,old,same⟩ := h
      refine ⟨v,?_,same.imp_right (fun hit => keepClash hit)⟩
      cases o with
      | none => exact old
      | some g =>
        simp only [stored,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at old ⊢
        split
        · rename_i present
          exfalso
          apply present.2
          rw [eq_of_beq present.1,Std.HashMap.mem_iff_isSome_getElem?,old]
          rfl
        · exact old
    · cases run; exact h
  · cases run
    obtain ⟨v,old,same⟩ := h
    cases o with
    | some g => exact ⟨v,old,same.imp_right (fun hit => keepClash hit)⟩
    | none =>
      by_cases key : (s.cur,p.lo,p.hi) = k
      · subst k
        refine ⟨a,by simp [stored],?_⟩
        rcases same with rfl | clash
        · by_cases eq : a = v
          · exact .inl eq
          · right
            change s.patTy.get? _ = some v at old
            simp [St.afterType,Std.HashMap.get?_eq_getElem?] at old ⊢
            simp [old,Ne.symm eq]
        · exact .inr (keepClash clash)
      · refine ⟨v,?_,same.imp_right (fun hit => keepClash hit)⟩
        simpa [stored,Std.HashMap.getElem?_insert,key] using old

private theorem PatternTrail.retain {o : Option String} {k : Site}
    (flow : PatternTrail s z) (h : seen s o k t) : seen z o k t := by
  induction flow with
  | other plain mono keep =>
    obtain ⟨v,old,same⟩ := h
    refine ⟨v,?_,same.imp_right (keep _)⟩
    cases o <;> simp only [stored,plain,mono] <;> exact old
  | note run => exact noteSeen run h
  | trans _ _ ih jh => exact jh (ih h)

private def table (s : St) (f : String) : Option String :=
  if s.inMono || s.synthetic then some f else none

private theorem noted {f : String}
    (note : (Check.notePat sp t).run s = .ok ((),m))
    (record : m.record = true) (owner : (m.inMono || m.synthetic) = true → m.within = some f) :
    seen m (table m f) (m.cur,sp.lo,sp.hi) t := by
  unfold Check.notePat at note
  cases flag : s.record <;>
    simp only [StateT.run_bind,StateT.run_get,pure_bind,flag,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte] at note
  · cases note; exact False.elim (by rw [record] at flag; contradiction)
  split at note
  · rename_i specialized
    split at note
    · rename_i key hit
      cases note
      have owner : s.within = some f := owner specialized
      cases hit.symm.trans owner
      simp only [seen,table,specialized,↓reduceIte,stored,St.afterType,
        Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,beq_iff_eq,true_and]
      split
      · exact ⟨_,rfl,.inl rfl⟩
      · rename_i old
        have mem := Decidable.of_not_not old
        simp only [Std.HashMap.getElem?_eq_some_getElem mem]
        refine ⟨_,rfl,?_⟩
        split
        · right; simp
        · rename_i eq
          exact .inl (by simpa using eq)
    · rename_i missing
      cases note
      exact False.elim (missing _ (owner specialized))
  · rename_i plain
    cases note
    exact ⟨t,by simp [table,plain,stored],.inl rfl⟩

/-- Even a conflicting later visit cannot delete the recorded type.
An ordinary write can be shadowed, but the selected slot is still present. -/
theorem patternPresent (note : (Check.notePat sp t).run s = .ok ((),m))
    (record : m.record = true) (unit : m.cur = c.unit)
    (owner : (m.inMono || m.synthetic) = true → m.within = some c.key)
    (flow : PatternTrail m c.st) : ∃ v, c.patTyRec c.unit sp = some v := by
  have h := flow.retain (noted note record owner)
  rw [unit] at h
  obtain ⟨v,hit,_⟩ := h
  cases mode : (m.inMono || m.synthetic) <;>
    simp only [table,mode,Bool.false_eq_true,↓reduceIte,stored] at hit
  · unfold Cx.patTyRec
    rw [hit]
    cases c.st.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) <;> exact ⟨_,rfl⟩
  exact ⟨v,by simp only [Cx.patTyRec,hit,Option.orElse]⟩

/-- Only the ordinary case needs a separate absence fact. A specialized
write supplies its own presence, even when a later visit disagrees. -/
theorem patternLookupAt (note : (Check.notePat sp t).run s = .ok ((),m))
    (record : m.record = true) (unit : m.cur = c.unit)
    (owner : (m.inMono || m.synthetic) = true → m.within = some c.key)
    (flow : PatternTrail m c.st)
    (ordinary : (m.inMono || m.synthetic) = false →
      c.st.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) = none)
    (scan : typeSite c sp .pattern = .ok ()) :
    c.patTyRec c.unit sp = some t := by
  have h := flow.retain (noted note record owner)
  rw [unit] at h
  obtain ⟨v,hit,eq⟩ := h
  have specific : (if c.st.monoPat.contains (c.key,c.unit,sp.lo,sp.hi) then some c.key
      else none) = table m c.key := by
    rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?]
    cases mode : (m.inMono || m.synthetic)
    · rw [ordinary mode]; simp [table,mode]
    · simp only [table,mode,↓reduceIte,stored] at hit ⊢
      rw [hit]; rfl
  have same : v = t := by
    rcases eq with eq | bad
    · exact eq
    · simp only [typeSite,specific,bad,↓reduceIte] at scan
      contradiction
  subst v
  cases mode : (m.inMono || m.synthetic)
  · simp only [table,mode,Bool.false_eq_true,↓reduceIte,stored] at hit
    simp only [Cx.patTyRec,ordinary mode,Option.orElse,hit]
  · simp only [table,mode,↓reduceIte,stored] at hit
    simp only [Cx.patTyRec,hit,Option.orElse]

/-- The callable case also supplies its owner in ordinary mode. -/
theorem patternLookup (note : (Check.notePat sp t).run s = .ok ((),m))
    (record : m.record = true) (unit : m.cur = c.unit) (owner : m.within = some c.key)
    (flow : PatternTrail m c.st)
    (ordinary : (m.inMono || m.synthetic) = false →
      c.st.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) = none)
    (scan : typeSite c sp .pattern = .ok ()) :
    c.patTyRec c.unit sp = some t :=
  patternLookupAt note record unit (fun _ => owner) flow ordinary scan

variable {a : ScanCx} {visit : ValueVisit} {bs : List Binder} {fuel : Nat}
  {mode : BodyLimits.Mode}

private theorem bindSuccess {α β : Type} {v : Except Problem α} {k : α → Except Problem β}
    {b : β} (ok : (v >>= k) = .ok b) : ∃ x, v = .ok x ∧ k x = .ok b := by
  cases v with
  | error => contradiction
  | ok x => exact ⟨x,rfl,ok⟩

private theorem loopSuccess {α β : Type} {xs : List α} {start final : β}
    {f : α → β → Except Problem (ForInStep β)}
    (ok : forIn xs start f = .ok final)
    (P : α → Prop)
    (step : ∀ x y, f x start = .ok y → P x ∧ y = .yield start) :
    final = start ∧ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨y,head,rest⟩ := bindSuccess ok
    obtain ⟨h,rfl⟩ := step _ _ head
    obtain ⟨eq,tail⟩ := ih rest
    exact ⟨eq,List.forall_mem_cons.mpr ⟨h,tail⟩⟩

/-- The suffix index is significant even for equal binders. For a
non-sequence domain there is no successful early exit from the loop. -/
def BinderScan (a : ScanCx) (visit : ValueVisit) (n : Nat) (b : Binder) : Prop :=
  match b with
  | .mk p dom pos =>
    0 < n ∧ typeSite a p.sp .pattern = .ok () ∧
    (∃ t, a.patTyRec a.unit p.sp = some t ∧ layout a p.sp t = .ok () ∧
      (simple p = none → pattern a true (n-1) t p = .ok ())) ∧
    (∀ e, dom = .in_ e → visit a (n-2) e = .ok ()) ∧
    ∀ te, dom = .type te → 4 ≤ n ∧
      ∀ t, a.patTyRec a.unit p.sp = some t →
        ∃ count, sizeOfDomain visit a pos (n-2) .typeDom t = .ok count

private def ProbeScan (a : ScanCx) (visit : ValueVisit) (fuel : Nat) (mode : Mode)
    (count : Nat) (pair : Binder × Nat) : Prop :=
  ∀ p e s t, pair.1 = .mk p (.in_ e) s → mode = .union → pair.2+1 < count →
    a.patTyRec a.unit p.sp = some t → a.toCx.closedValues t = true →
    ∃ size, sizeOfDomain visit a s (fuel-pair.2-1) .tyDom t = .ok size

set_option maxHeartbeats 1400000 in
private theorem scanLoop {done : Bool} (other : (mode == .sequence) = false)
    (scan : domains visit a fuel mode bs = .ok done) :
    done = true ∧ ∀ pair ∈ bs.zipIdx, BinderScan a visit (fuel-pair.2) pair.1 ∧
      ProbeScan a visit fuel mode bs.length pair := by
  unfold domains at scan
  obtain ⟨last,loop,result⟩ := bindSuccess scan
  suffices h : last = (none,()) ∧ ∀ pair ∈ bs.zipIdx, BinderScan a visit (fuel-pair.2) pair.1 ∧
      ProbeScan a visit fuel mode bs.length pair by
    obtain ⟨rfl,entries⟩ := h
    cases result
    exact ⟨rfl,entries⟩
  refine loopSuccess loop _ ?_
  rintro ⟨⟨p,d,s⟩,j⟩ y head
  simp only [other,Bool.false_and,Bool.false_eq_true,↓reduceIte] at head
  obtain ⟨_,room,more⟩ := bindSuccess head
  obtain ⟨_,site,more⟩ := bindSuccess more
  split at more
  · rename_i t hit
    obtain ⟨_,lay,more⟩ := bindSuccess more
    have paid : 0 < fuel-j := by
      unfold budget at room
      split at room
      · contradiction
      · rename_i positive; exact Nat.pos_of_ne_zero (by simpa using positive)
    have result : ∀ (h : simple p = none → pattern a true (fuel-j-1) t p = .ok ()),
        BinderScan a visit (fuel-j) (.mk p d s) ↔
          (∀ e, d = .in_ e → visit a (fuel-j-2) e = .ok ()) ∧
          ∀ te, d = .type te → 4 ≤ fuel-j ∧
            ∀ u, a.patTyRec a.unit p.sp = some u →
              ∃ count, sizeOfDomain visit a s (fuel-j-2) .typeDom u = .ok count := by
      intro h
      exact ⟨fun q => q.2.2.2,fun v => ⟨paid,site,⟨_,hit,lay,h⟩,v⟩⟩
    clear scan loop head
    split at more
    all_goals
      first
        | obtain ⟨_,pat,more⟩ := bindSuccess more
          rw [result (fun _ => pat)]
        | rename_i named
          rw [result (by intro e; rw [e] at named; contradiction)]
      have typed : ∀ te, d = .type te → 4 ≤ fuel-j ∧
          ∀ u, a.patTyRec a.unit p.sp = some u →
            ∃ count, sizeOfDomain visit a s (fuel-j-2) .typeDom u = .ok count := by
        intro te eq
        subst d
        constructor
        · have h := more
          generalize fuel-j = q at h ⊢
          match q with
          | 0 | 1 | 2 | 3 => contradiction
          | _+4 => omega
        · intro u read
          rw [hit] at read
          cases read
          obtain ⟨_,size,_⟩ := bindSuccess more
          exact ⟨_,size⟩
      have probe : ProbeScan a visit fuel mode bs.length (.mk p d s,j) := by
        intro q e loc u eq kind later read closed
        cases eq
        rw [hit] at read
        cases read
        subst mode
        change j+1 < bs.length at later
        simp only [show (Mode.union == Mode.union) = true from rfl,
          show (Mode.union == Mode.sum) = false from rfl,decide_eq_true later,
          closed,Bool.true_and,Bool.false_eq_true,↓reduceIte] at more
        split at more
        all_goals
          obtain ⟨_,_,tail⟩ := bindSuccess more
          obtain ⟨_,probe,_⟩ := bindSuccess tail
          obtain ⟨_,size,_⟩ := bindSuccess probe
          exact ⟨_,size⟩
      cases d <;> simp only [Bind.bind,Except.bind,pure,Except.pure] at more
      all_goals repeat' first | contradiction | split at more
      all_goals
        cases more
        refine ⟨⟨⟨?_,typed⟩,probe⟩,rfl⟩
        intro e eq
        cases eq <;> assumption
  · contradiction

theorem domainScans {done : Bool} (other : (mode == .sequence) = false)
    (scan : domains visit a fuel mode bs = .ok done) :
    ∀ pair ∈ bs.zipIdx, BinderScan a visit (fuel-pair.2) pair.1 :=
  fun pair mem => ((scanLoop other scan).2 pair mem).1

/-- Recover the entry at the end of a checked prefix, with the fuel
at that position. The scan starts one step above the binder loop. -/
theorem scanAtPrefix {left : List Binder} {b : Binder} {n : Nat} {done : Bool}
    (other : (mode == .sequence) = false)
    (scan : domains visit a (fuel+1) mode (left ++ b :: bs) = .ok done)
    (cost : n + left.length = fuel) : BinderScan a visit (n+1) b := by
  have mem : (b,left.length) ∈ (left ++ b :: bs).zipIdx := by
    rw [List.zipIdx_append,List.zipIdx_cons,Nat.zero_add]
    exact List.mem_append_right _ (.head _)
  have h := domainScans other scan _ mem
  change BinderScan a visit (fuel+1-left.length) b at h
  rwa [show fuel+1-left.length = n+1 by omega] at h

/-- Recover the extra size scan for a closed expression domain
with a nonempty suffix. Read its size at this prefix's fuel, even
when identical binders occur more than once. -/
theorem unionSizeAtPrefix {left : List Binder} {p : Pattern} {e : Expr}
    {n : Nat} {done : Bool}
    (scan : domains visit a (fuel+1) .union (left ++ .mk p (.in_ e) sp :: bs) = .ok done)
    (cost : n + left.length = fuel) (later : bs ≠ [])
    (read : a.patTyRec a.unit p.sp = some t) (closed : a.toCx.closedValues t = true) :
    ∃ count, sizeOfDomain visit a sp n .tyDom t = .ok count := by
  have mem : (Binder.mk p (.in_ e) sp,left.length) ∈ (left ++ .mk p (.in_ e) sp :: bs).zipIdx := by
    rw [List.zipIdx_append,List.zipIdx_cons,Nat.zero_add]
    exact List.mem_append_right _ (.head _)
  have probe := ((scanLoop (mode := .union) rfl scan).2 _ mem).2
  have next : left.length+1 < (left ++ Binder.mk p (.in_ e) sp :: bs).length := by
    simp only [List.length_append,List.length_cons]
    have : bs.length ≠ 0 := fun h => later (List.length_eq_zero_iff.mp h)
    omega
  have size := probe p e sp t rfl rfl next read closed
  simp only [show fuel+1-left.length-1 = n by omega] at size
  exact size

/-- The two remaining facts for a committed pattern occurrence. The
ordinary lookup must exclude a specialized entry at the same owner. -/
structure PatternHistory (m : St) (c : Cx) (sp : Span) : Prop where
  trail : PatternTrail m c.st
  ordinary : (m.inMono || m.synthetic) = false →
    c.st.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) = none

theorem BinderScan.checked {p : Pattern} {dom : Domain} {pos : Span} {n : Nat}
    (scan : BinderScan a visit n (.mk p dom pos))
    (state : c.st = a.st) (home : c.unit = a.unit) (key : c.key = a.key)
    (note : (Check.notePat p.sp t).run s = .ok ((),m))
    (record : m.record = true) (unit : m.cur = c.unit) (owner : m.within = some c.key)
    (hist : PatternHistory m c p.sp) :
    c.patTyRec c.unit p.sp = some t ∧
      (∃ τ, Front.lay c.st Front.layDepth t = some τ) ∧
      (simple p = none → pattern a true (n-1) t p = .ok ()) := by
  obtain ⟨_,site,⟨u,read,lay,pat⟩,_⟩ := scan
  have seen := patternLookup (c := a.toCx) note record (unit.trans home)
    (owner.trans (congrArg some key)) (state ▸ hist.trail)
    (by rw [← state,← home,← key]; exact hist.ordinary) site
  rw [seen] at read
  cases read
  refine ⟨?_,?_,pat⟩
  · unfold Cx.patTyRec
    rw [state,home,key]
    exact seen
  · rw [state]
    unfold layout at lay
    cases result : Front.lay a.st Front.layDepth t with
    | some τ => exact ⟨_,rfl⟩
    | none =>
      rw [result] at lay
      obtain ⟨_,_,bad⟩ := bindSuccess lay
      contradiction

variable {n d : Nat} {b : Block}

/-- The walk must also be valid in the saved scope of a range
endpoint. Its action on the binder's own context is insufficient. -/
def domainWalk (d : Nat) : ValueVisit :=
  fun a n e => Failure.visit d a n (.value e)

/-- Restore this key's saved unit, record owner and annotation scope. -/
def boundScope (base : Cx) (key : String) (u : Nat) : ScanCx :=
  { base with
    unit := u
    key := base.st.boundOwner key
    source := Thunk.mk fun _ => some (base.st.boundContext key) }

/-- The allowance here belongs to the visited expression. -/
def EndpointVisit (d n : Nat) (base : Cx) (key : String) : Prop :=
  ∃ e u adjust, base.st.boundExprs.get? key = some (e,u,adjust) ∧
    domainWalk d (boundScope base key u) n e = .ok ()

theorem EndpointVisit.room {key : String} (ok : EndpointVisit d n c key) : 0 < n := by
  obtain ⟨e,u,_,_,run⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨_,_,next⟩ := bindSuccess run
    obtain ⟨_,paid,_⟩ := bindSuccess next
    apply Decidable.byContradiction
    intro low
    rw [show n = 0 by omega] at paid
    simp [budget,stop] at paid

section
open BodyLayout (Sizing)
open BodyLayout.Sizing

/-- A successful count requires the bound record for every listed
target, even for a product whose first component has size zero. -/
private def RecordedTargets (a : ScanCx) (x : Sizing) : Prop :=
  ∀ {m}, x.result = .ok m → ∀ {key fuel}, (key,fuel) ∈ x.targets →
    (a.st.boundExprs.get? key).isSome = true

private theorem noTargets {x : Sizing} (empty : x.targets = []) : RecordedTargets a x := by
  intro _ _ _ _ mem
  rw [empty] at mem
  contradiction

private theorem RecordedTargets.next {x : Sizing} {f : Nat → Sizing}
    (left : RecordedTargets a x) (right : ∀ m, RecordedTargets a (f m)) :
    RecordedTargets a (x.next f) := by
  intro n ok key fuel mem
  unfold Sizing.next at ok mem
  cases hit : x.result with
  | error err =>
    rw [hit] at ok
    change x.result = .ok n at ok
    rw [hit] at ok
    contradiction
  | ok m =>
    rw [hit] at ok mem
    rcases List.mem_append.mp mem with part | part
    · exact left hit part
    · exact right m ok part

private theorem foldTargets {α : Type} {f : α → Sizing}
    (each : ∀ i, RecordedTargets a (f i)) (op : Nat → Nat → Nat) (xs : List α) (start : Nat) :
    RecordedTargets a (Sizing.fold f op xs start) := by
  induction xs generalizing start with
  | nil => exact noTargets rfl
  | cons i _ ih => exact RecordedTargets.next (each i) fun m => ih (op start m)

private theorem productTargets {f : Check.Ty → Sizing}
    (each : ∀ t, RecordedTargets a (f t)) (ts : List Check.Ty) :
    RecordedTargets a (Sizing.product f ts) := by
  apply RecordedTargets.next (foldTargets each _ ts 1)
  intro m
  split <;> exact noTargets rfl

private theorem boundTargets (key : String) (n : Nat) :
    RecordedTargets a (Sizing.bound a n key) := by
  intro m ok k fuel mem
  obtain ⟨rfl,rfl⟩ : k = key ∧ fuel = n-2 := by simpa [Sizing.bound] using mem
  simp only [Sizing.bound] at ok
  split at ok
  · assumption
  · contradiction

private theorem intervalTargets (lo hi : String) (n : Nat) :
    RecordedTargets a (Sizing.interval a n lo hi) := by
  apply RecordedTargets.next (boundTargets lo n)
  intro _
  apply RecordedTargets.next (boundTargets hi n)
  intro _
  split <;> exact noTargets rfl

private theorem sizedRecords (n : Nat) (step : DomainStep) (t : Check.Ty) :
    RecordedTargets a (ofType a n step t) := by
  induction n generalizing step t with
  | zero => exact noTargets rfl
  | succ n ih =>
    cases step with
    | typeDom => exact ih _ _
    | tyDom =>
      cases t <;> try first | exact noTargets rfl | exact intervalTargets _ _ _
      case set u => exact RecordedTargets.next (ih .typeDom u) fun _ => noTargets rfl
      case map k v =>
        exact RecordedTargets.next (ih .typeDom k) fun _ =>
          RecordedTargets.next (ih .typeDom v) fun _ => noTargets rfl
      case def_ i =>
        unfold ofType
        dsimp only
        cases a.st.types[i]? with
        | none => exact noTargets rfl
        | some decl =>
          obtain ⟨_,kind⟩ := decl
          cases kind <;> exact noTargets rfl
    | tyVals =>
      cases t <;> try first | exact ih _ _ | exact productTargets (ih .tyVals) _
      case def_ i =>
        unfold ofType
        dsimp only
        cases a.st.types[i]? with
        | none => exact ih _ _
        | some decl =>
          obtain ⟨_,kind⟩ := decl
          cases kind <;> first | exact ih _ _ | exact productTargets (ih .tyVals) _
    | variantVals =>
      exact foldTargets (fun (k : Check.Ctor) => productTargets (ih .tyVals) (k.fields.map (·.ty))) _ _ _

/-- Fuel is indexed by occurrence. Repeated keys can occur at
different depths of the same type. -/
structure SizedVisits (d n : Nat) (a : ScanCx) (t : Check.Ty) : Prop where
  counted : ∃ m, (ofType a n .typeDom t).result = .ok m
  endpoint : ∀ {key fuel}, (key,fuel) ∈ (ofType a n .typeDom t).targets →
    EndpointVisit d fuel a key

theorem sizedVisits {count : Nat}
    (size : sizeOfDomain (domainWalk d) a sp n .typeDom t = .ok count) :
    SizedVisits d n a t := by
  obtain ⟨ok,paid⟩ := (accounts _ _ _ _ _ _).ok size
  refine ⟨⟨_,ok⟩,?_⟩
  intro key fuel target
  obtain ⟨⟨e,u,adjust⟩,record⟩ := Option.isSome_iff_exists.mp
    (sizedRecords n .typeDom t ok target)
  exact ⟨e,u,adjust,record,paid target record⟩

private theorem intervalKeys {lo hi : String} {count : Nat}
    (ok : (Sizing.interval a n lo hi).result = .ok count) :
    (Sizing.interval a n lo hi).targets = [(lo,n-2),(hi,n-2)] := by
  by_cases hl : lo ∈ a.st.boundExprs <;> by_cases hh : hi ∈ a.st.boundExprs <;>
    simp [Sizing.interval,Sizing.next,Sizing.bound,hl,hh] at ok ⊢
  cases boundValue a lo <;> cases boundValue a hi <;> rfl

/-- The typeDom, tyDom, trBound and trAt dispatches precede both
value visits in a direct range. -/
theorem rangeVisits {lo hi : String} {count : Nat}
    (size : sizeOfDomain (domainWalk d) a sp n .typeDom (.range lo hi) = .ok count) :
    EndpointVisit d (n-4) a lo ∧ EndpointVisit d (n-4) a hi := by
  match n with
  | 0 | 1 => contradiction
  | k+2 =>
    obtain ⟨⟨m,ok⟩,each⟩ := sizedVisits size
    change (Sizing.interval a k lo hi).result = .ok m at ok
    change ∀ {key fuel}, (key,fuel) ∈ (Sizing.interval a k lo hi).targets → _ at each
    rw [intervalKeys ok] at each
    rw [show k+2-4 = k-2 by omega]
    exact ⟨each (.head _),each (.tail _ (.head _))⟩

end

theorem BinderScan.sizedVisits {p : Pattern} {te : TypeExpr}
    (site : BinderScan a (domainWalk d) (n+2) (.mk p (.type te) sp))
    (read : a.patTyRec a.unit p.sp = some t) :
    SizedVisits d n a t := by
  obtain ⟨_,size⟩ := (site.2.2.2.2 te rfl).2 _ read
  exact BodyQuant.sizedVisits size

theorem BinderScan.rangeVisits {p : Pattern} {te : TypeExpr} {lo hi : String}
    (site : BinderScan a (domainWalk d) (n+2) (.mk p (.type te) sp))
    (read : a.patTyRec a.unit p.sp = some (.range lo hi)) :
    EndpointVisit d (n-4) a lo ∧ EndpointVisit d (n-4) a hi := by
  obtain ⟨_,size⟩ := (site.2.2.2.2 te rfl).2 _ read
  exact BodyQuant.rangeVisits size

/-- The residual block is visited even when the binder list is empty.
Its positive budget pays for the last quantifier dispatch. -/
structure BooleanScan (c : Cx) (n d : Nat) (bs : List Binder) (b : Block) : Prop where
  room : bs.length < n-2
  body : Scanned d c (n-1-bs.length-2) (.block false b)
  entries : ∃ (a : ScanCx) (done : Bool), a.toCx = c ∧
    domains (domainWalk d) a (n-1) .set bs = .ok done ∧
    ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e)

private theorem scanResult {done : Bool}
    (plain : c.wantAtRec c.unit sp = none)
    (run : domains (domainWalk d) a ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1)
      .set bs = .ok done)
    (same : a.toCx = c)
    (child : ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e))
    (tail : Scanned d c ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1-bs.length-2)
      (.block false b)) : BooleanScan c n d bs b := by
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at run tail
  refine ⟨?_,tail,_,_,same,run,child⟩
  have positive : 0 < n-1-bs.length-2 := by
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨xs,x,s⟩ := b
      unfold Scanned at tail
      obtain ⟨_,paid,_⟩ := bindSuccess tail
      apply Nat.pos_of_ne_zero
      intro bad
      rw [bad] at paid
      contradiction
  omega

theorem booleanScan (all : Bool) (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c n (.value (.mk
      (.quant (if all then .all else .exists_) bs b) sp))) :
    BooleanScan c n d bs b := by
  cases all <;> unfold Scanned at scan
  all_goals
    obtain ⟨_,_,more⟩ := bindSuccess scan
    obtain ⟨_,_,more⟩ := bindSuccess more
    obtain ⟨_,dom,tail⟩ := bindSuccess more
    exact scanResult plain dom rfl (fun _ _ h => h) tail

variable {value : Expr} {filter : Option Expr}

/-- A union scan always visits its projection. Sequence comprehensions
can exit early and are excluded from this rule. -/
structure UnionScan (c : Cx) (n d : Nat) (bs : List Binder) (value : Expr) : Prop where
  room : bs.length < n
  project : AtTypeScan d c (n-bs.length) value
  entries : ∃ (a : ScanCx), a.toCx = c ∧
    domains (domainWalk d) a n .union bs = .ok true ∧
    ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e)

private theorem unionResult {done : Bool}
    (plain : c.wantAtRec c.unit sp = none)
    (run : domains (domainWalk d) a ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1)
      .union bs = .ok done)
    (same : a.toCx = c)
    (child : ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e))
    (project : AtTypeScan d c ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1-bs.length)
      value) : UnionScan c (n-1) d bs value := by
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at run project
  have reached := (scanLoop (mode := .union) rfl run).1
  subst done
  refine ⟨?_,project,_,same,run,child⟩
  have pos : n-1-bs.length ≠ 0 := by
    intro low
    rw [low] at project
    unfold AtTypeScan at project
    cases project
  omega

theorem setScan (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c n (.value (.mk (.setOf value bs filter) sp))) :
    bs ≠ [] ∧ UnionScan c (n-1) d bs value ∧
      ∀ f, filter = some f → AtTypeScan d c (n-1-bs.length) f := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  cases bs with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨done,run,tail⟩ := bindSuccess more
    have reached := (scanLoop (mode := .union) rfl run).1
    subst done
    obtain ⟨_,project,rest⟩ := bindSuccess tail
    refine ⟨by simp,unionResult plain run rfl (fun _ _ h => h) project,?_⟩
    intro f eq
    subst filter
    have paid : AtTypeScan d c ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1-
        (b :: bs).length) f := rest
    simpa only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] using paid

theorem tupleMapScan {keys : List Expr} {key : Span}
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c n (.value (.mk
      (.mapOf (.mk (.tuple keys) key) value bs) sp))) :
    keyMatches (.mk (.tuple keys) key) bs = true ∧
    UnionScan c (n-1) d bs (.mk (.tuple keys) key) ∧
    AtTypeScan d c (n-1-bs.length-1) value := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  dsimp only [Expr.k,Expr.sp] at more
  split at more
  · rename_i eq
    obtain ⟨_,run,tail⟩ := bindSuccess more
    obtain ⟨_,project,rest⟩ := bindSuccess tail
    refine ⟨eq,unionResult plain run rfl (fun _ _ h => h) project,?_⟩
    have paid : AtTypeScan d c ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1-
        bs.length-1) value := rest
    simpa only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] using paid
  · contradiction

private theorem singleResult {item : Binder} {done : Bool}
    (plain : c.wantAtRec c.unit sp = none)
    (run : domains (domainWalk d) a ((n+2 - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1+1)
      .set [item] = .ok done)
    (same : a.toCx = c)
    (child : ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e))
    (tail : AtTypeScan d c ((n+2 - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1) value) :
    AtTypeScan d c (n+1) value ∧
    ∃ (a : ScanCx), a.toCx = c ∧ BinderScan a (domainWalk d) (n+2) item ∧
      ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e) := by
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at run tail
  exact ⟨tail,a,same,domainScans (mode := .set) rfl run (item,0)
    (by rw [List.zipIdx_cons]; exact .head _),child⟩

/-- A single-name key is checked against the binder name. Its domain
receives one extra dispatch relative to the tuple-key union route. -/
theorem nameMapScan {x y : Ident} {path kp key pos binder : Span} {dom : Domain}
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+2) (.value (.mk
      (.mapOf (.mk (.path ⟨[y],kp⟩) key) value
        [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]) sp))) :
    y.text = x.text ∧ AtTypeScan d c (n+1) value ∧
    ∃ (a : ScanCx), a.toCx = c ∧
      BinderScan a (domainWalk d) (n+2) (.mk (.mk (.path ⟨[x],path⟩) pos) dom binder) ∧
      ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e) := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  dsimp only [Expr.k,Expr.sp] at more
  split at more
  · rename_i eq
    change ([x.text] == [y.text]) = true at eq
    obtain ⟨_,run,tail⟩ := bindSuccess more
    exact ⟨(List.cons.inj (eq_of_beq eq)).1.symm,
      singleResult plain run rfl (fun _ _ h => h) tail⟩
  · contradiction

/-- The two parent rules cover every map comprehension that passes
the scan. Empty, qualified and multi-name non-tuple keys cannot pass. -/
inductive MapShape : Expr → List Binder → Prop where
  | name {x y : Ident} {kp path key pos binder : Span} {dom : Domain}
      (same : y.text = x.text) :
      MapShape (.mk (.path ⟨[y],kp⟩) key) [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder]
  | tuple {keys key bs} (ok : keyMatches (.mk (.tuple keys) key) bs = true) :
      MapShape (.mk (.tuple keys) key) bs

private theorem oneName {xs : List Binder} {y : Ident} {kp key : Span}
    (hit : xs.mapM (fun (.mk p _ _) => simple p) = some [y.text]) :
    MapShape (.mk (.path ⟨[y],kp⟩) key) xs := by
  cases xs with
  | nil => cases hit
  | cons item rest =>
    obtain ⟨p,dom,binder⟩ := item
    rw [List.mapM_cons] at hit
    obtain ⟨s,head,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ss,more,endList⟩ := Option.bind_eq_some_iff.mp tail
    cases endList
    cases rest with
    | cons =>
      rw [List.mapM_cons] at more
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp tail
      cases bad
    | nil =>
      change simple p = some y.text at head
      unfold simple at head
      split at head
      · rename_i x path pos
        exact .name (Option.some.inj head).symm
      · contradiction

private theorem checkedShape {e : Expr} (ok : keyMatches e bs = true) : MapShape e bs := by
  obtain ⟨kind,key⟩ := e
  have h := ok
  unfold keyMatches at h
  cases hit : bs.mapM (fun (.mk p _ _) => simple p) with
  | none => erw [hit] at h; contradiction
  | some names =>
    erw [hit] at h
    cases kind <;> try contradiction
    case path p =>
      obtain ⟨xs,kp⟩ := p
      match xs with
      | [y] =>
        change (names == [y.text]) = true at h
        rw [eq_of_beq h] at hit
        exact oneName hit
      | [] | _ :: _ :: _ => contradiction
    case tuple => exact .tuple ok

theorem mapShape {e : Expr}
    (scan : Scanned (d+1) c n (.value (.mk (.mapOf e value bs) sp))) :
    MapShape e bs := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  dsimp only [Expr.k,Expr.sp] at more
  split at more
  · rename_i ok
    exact checkedShape ok
  · contradiction

/-- A sum or choose must consume exactly one name. The body starts
at the same allowance as the checked expression inside binderDom. -/
structure NamedScan (mode : BodyLimits.Mode) (c : Cx) (n d : Nat) (bs : List Binder) (b : Block) : Prop where
  form : ∃ x path sp dom pos, bs = [.mk (.mk (.path ⟨[x],path⟩) sp) dom pos]
  body : Scanned d c n (.block false b)
  entry : ∃ (a : ScanCx), a.toCx = c ∧
    domains (domainWalk d) a (n+2) mode bs = .ok true ∧
    ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e)

private theorem namedResult {done : Bool}
    (plain : c.wantAtRec c.unit sp = none) (other : (mode == .sequence) = false)
    (one : (bs.length == 1 && bs.all fun (.mk p _ _) => (simple p).isSome) = true)
    (run : domains (domainWalk d) a ((n+2 - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1+1)
      mode bs = .ok done)
    (same : a.toCx = c)
    (child : ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e))
    (tail : Scanned d c ((n+2 - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1-1)
      (.block false b)) : NamedScan mode c n d bs b := by
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at run tail
  obtain ⟨len,names⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨⟨p,dom,pos⟩,rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq len)
  refine ⟨?_,tail,a,same,?_,child⟩
  · simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true] at names
    unfold simple at names
    split at names
    · exact ⟨_,_,_,_,_,rfl⟩
    · contradiction
  · rw [← (scanLoop other run).1]; exact run

theorem namedScan (sum : Bool) (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+2) (.value (.mk
      (.quant (if sum then .sum else .choose) bs b) sp))) :
    NamedScan (if sum then .sum else .choose) c n d bs b := by
  cases sum <;> unfold Scanned at scan
  all_goals
    obtain ⟨_,_,more⟩ := bindSuccess scan
    obtain ⟨_,_,more⟩ := bindSuccess more
    dsimp only [Expr.k,Expr.sp] at more
    split at more
    · rename_i one
      obtain ⟨_,run,tail⟩ := bindSuccess more
      exact namedResult plain (by rfl) one run rfl (fun _ _ h => h) tail
    · contradiction

/-- The checker also admits sequences for sum. A surviving sequence
recording makes this particular scan fail at the domain visit. -/
theorem sumNotSequence {x : Ident} {path pos : Span} {e : Expr} {u : Check.Ty}
    (scan : NamedScan .sum c n d [.mk (.mk (.path ⟨[x],path⟩) sp) (.in_ e) pos] b) :
    c.tyAtRec c.unit e.sp ≠ some (.seq u) := by
  intro seq
  obtain ⟨ctx,rfl,run,_⟩ := scan.entry
  unfold domains at run
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.forIn_cons,List.forIn_nil,
    simple,typed,seq] at run
  obtain ⟨_,loop,_⟩ := bindSuccess run
  obtain ⟨_,head,_⟩ := bindSuccess loop
  obtain ⟨_,_,more⟩ := bindSuccess head
  obtain ⟨_,_,more⟩ := bindSuccess more
  split at more
  · obtain ⟨_,_,bad⟩ := bindSuccess more
    contradiction
  · contradiction

/-- Visits left after the final trAny dispatch, shared by all alternatives. -/
def ArmScans (d : Nat) (c : Cx) (n : Nat) : AnyBody → Prop
  | .arms es => ∀ e ∈ es, Scanned d c n (.action e)
  | .block body => Scanned d c n (.block true body)

/-- Even an empty list of arms must pay for the final dispatch. -/
theorem armScans {body : AnyBody}
    (scan : Scanned (d+1) c n (.action (.mk (.any bs body) sp))) :
    bs.length + 2 ≤ n ∧ ArmScans d c (n-2-bs.length) body := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt scan.actionRoom)
  change Failure.visit (d+1) _ (n+1) (.action (.mk (.any bs body) sp)) = .ok () at scan
  rw [Failure.choiceRun] at scan
  obtain ⟨_,_,tail⟩ := bindSuccess scan
  have cost : n-bs.length-1 = n+1-2-bs.length := by omega
  cases body with
  | block body =>
    have last : Scanned d c (n-bs.length-1) (.block true body) := tail
    rw [cost] at last
    refine ⟨?_,last⟩
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨xs,e,pos⟩ := body
      unfold Scanned at last
      obtain ⟨_,paid,_⟩ := bindSuccess last
      apply Decidable.byContradiction
      intro tooMany
      rw [show n+1-2-bs.length = 0 by omega] at paid
      contradiction
  | arms es =>
    cases es with
    | nil =>
      have paid : budget c sp (n-bs.length) "any" = .ok () := tail
      refine ⟨?_,by simp [ArmScans]⟩
      apply Decidable.byContradiction
      intro tooMany
      rw [show n-bs.length = 0 by omega] at paid
      contradiction
    | cons e es =>
      obtain ⟨_,loop,_⟩ := bindSuccess tail
      obtain ⟨_,each⟩ := loopSuccess loop
        (fun x => Scanned d c (n-bs.length-1) (.action x)) (by
          intro x y h
          obtain ⟨_,ok,endLoop⟩ := bindSuccess h
          cases endLoop
          exact ⟨ok,rfl⟩)
      rw [cost] at each
      have room := (each e (.head _)).actionRoom
      exact ⟨by omega,each⟩

/-- The scan spends one unit entering trOneOfMaps. It reserves
the final trPicks dispatch as well as the last value-set read. -/
structure PickVisits (d : Nat) (c : Cx) (n : Nat) (keys vals : Expr) : Prop where
  left : Scanned d c (n-1) (.value keys)
  right : Scanned d c (n-1) (.value vals)
  paid : ∀ count, enumeration c keys = .ok (.closed count) →
    count < n-1 ∧ (0 < count → AtTypeScan d c (n-1-count) vals)

/-- The same map draw runs in a choice binder and in a one_of let.
The caller supplies the fuel after paying for its own dispatch. -/
private theorem pickSuccess {a : ScanCx} {keys vals : Expr}
    (scan : Failure.mapPicks d a n keys vals = .ok ()) :
    Failure.visit d a (n-1) (.value keys) = .ok () ∧
    Failure.visit d a (n-1) (.value vals) = .ok () ∧
    ∀ count, enumeration a keys = .ok (.closed count) →
      count < n-1 ∧ (0 < count → Failure.expected d a (n-1-count) vals = .ok ()) := by
  rw [Failure.picksRun] at scan
  obtain ⟨_,left,more⟩ := bindSuccess scan
  obtain ⟨_,right,last⟩ := bindSuccess more
  refine ⟨left,right,?_⟩
  intro count found
  rw [found] at last
  obtain ⟨_,room,checked⟩ := bindSuccess last
  have positive : 0 < n-1-count := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq] at room
    contradiction
  refine ⟨by omega,?_⟩
  intro nonempty
  simp only [nonempty,↓reduceIte] at checked
  exact checked

/-- The shared choice judgment distinguishes a simple map draw from
an ordinary domain. Both branches use the indexed allowance. -/
def AnyEntry (d : Nat) (c : Cx) (n : Nat) (item : Binder) : Prop :=
  (∀ keys vals, Failure.ChoiceMap item keys vals → PickVisits d c (n-1) keys vals) ∧
  ((¬ ∃ keys vals, Failure.ChoiceMap item keys vals) →
    ∃ (a : ScanCx) (done : Bool), a.toCx = c ∧
      domains (domainWalk d) a n .set [item] = .ok done ∧
      ∀ j e, domainWalk d a j e = .ok () → Scanned d c j (.value e))

theorem anyEntries {body : AnyBody}
    (scan : Scanned (d+1) c (n+1) (.action (.mk (.any bs body) sp))) :
    ∀ pair ∈ bs.zipIdx, AnyEntry d c (n-pair.2) pair.1 := by
  change Failure.visit (d+1) _ (n+1) (.action (.mk (.any bs body) sp)) = .ok () at scan
  rw [Failure.choiceRun,Failure.choiceInputsRun] at scan
  obtain ⟨_,inputs,_⟩ := bindSuccess scan
  obtain ⟨_,loop,_⟩ := bindSuccess inputs
  refine (loopSuccess loop _ ?_).2
  rintro ⟨item,i⟩ y head
  dsimp only at head
  obtain ⟨_,entry,done⟩ := bindSuccess head
  cases done
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro keys vals shape
    rw [shape.run] at entry
    obtain ⟨left,right,paid⟩ := pickSuccess entry
    exact ⟨left,right,paid⟩
  · intro plain
    rw [Failure.choiceOrdinary plain] at entry
    obtain ⟨_,domain,_⟩ := bindSuccess entry
    exact ⟨_,_,rfl,domain,fun _ _ h => h⟩

/-- The statement scanner supplies the entire remaining allowance. -/
theorem drawVisits {keys vals : Expr} (scan : PicksScan c n keys vals) :
    PickVisits 1000 c n keys vals := by
  change Failure.mapPicks 1000 _ n keys vals = .ok () at scan
  obtain ⟨left,right,paid⟩ := pickSuccess scan
  exact ⟨left,right,paid⟩

/-- Literal loops charge an additional unit at each source index.
Repeated expressions or pairs still have different positions. -/
theorem mapVisits {pairs : List (Expr × Expr)} (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+1) (.value (.mk (.map pairs) sp))) :
    pairs.length < n ∧ ∀ i x y, pairs[i]? = some (x,y) →
      AtTypeScan d c (n-1-i) x ∧ AtTypeScan d c (n-1-i) y := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  obtain ⟨_,loop,last⟩ := bindSuccess more
  have paidOff : n+1 - (if (c.wantAtRec c.unit sp).isSome then 1 else 0) - 1 = n := by
    rw [plain]; rfl
  erw [paidOff] at loop last
  obtain ⟨_,each⟩ := loopSuccess loop
    (fun item => AtTypeScan d c (n-1-item.2) item.1.1 ∧ AtTypeScan d c (n-1-item.2) item.1.2) (by
      rintro ⟨⟨x,y⟩,i⟩ z run
      obtain ⟨_,key,more⟩ := bindSuccess run
      obtain ⟨_,value,done⟩ := bindSuccess more
      cases done
      exact ⟨⟨key,value⟩,rfl⟩)
  refine ⟨?_,fun i x y hit => each ((x,y),i) (List.mem_zipIdx_iff_getElem?.mpr hit)⟩
  have paid : budget c sp (n-pairs.length) "map entries" = .ok () := last
  apply Nat.lt_of_sub_pos
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq] at paid
  contradiction


/-- An empty brace literal may denote a map. Recover the actual recorded
layout from the scan, including the check for a supported empty type. -/

theorem setVisits {xs : List Expr} (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+1) (.value (.mk (.set xs) sp))) :
    xs.length < n ∧ (∀ i x, xs[i]? = some x → AtTypeScan d c (n-1-i) x) ∧
    (xs = [] → (∃ σ, c.tyAt sp = .ok (.set σ)) ∨ (∃ k v, c.tyAt sp = .ok (.map k v))) := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  simp only [Expr.k] at more
  have paidOff : n+1 - (if (c.wantAtRec c.unit sp).isSome then 1 else 0) - 1 = n := by
    rw [plain]; rfl
  erw [paidOff] at more
  cases xs with
  | nil =>
    obtain ⟨_,empty,tail⟩ := bindSuccess more
    obtain ⟨_,_,paid⟩ := bindSuccess tail
    refine ⟨?_,by simp,fun _ => ?_⟩
    · cases n <;> first | contradiction | simp
    · change (do
        let some t := typed c sp | missing c sp "empty literal"
        match false, Front.lay c.st Front.layDepth t with
        | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => pure ()
        | _, _ => stop c sp .emptyLiteralType (if false then "[]" else "{}") : Result) = _ at empty
      split at empty
      · rename_i t hit
        split at empty <;> try contradiction
        all_goals
          rename_i eq
          simp only [typed] at hit
          simp only [Cx.tyAt,Cx.checkTy,hit,Cx.lay,Bind.bind,Except.bind,pure,Except.pure,eq]
          first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl⟩
      · contradiction
  | cons a as_ =>
    obtain ⟨_,loop,last⟩ := bindSuccess more
    obtain ⟨_,each⟩ := loopSuccess loop (fun item => AtTypeScan d c (n-1-item.2) item.1) (by
      rintro ⟨x,i⟩ z run
      obtain ⟨_,value,done⟩ := bindSuccess run
      cases done
      exact ⟨value,rfl⟩)
    refine ⟨?_,fun i x hit => each (x,i) (List.mem_zipIdx_iff_getElem?.mpr hit),nofun⟩
    have paid : budget c sp (n-(a::as_).length) "literal list" = .ok () := last
    apply Nat.lt_of_sub_pos
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq] at paid
    contradiction


def probeBits (c : Cx) (a b : Expr) : Bool :=
  [a,b].any fun v =>
    (typed c v.sp >>= Front.lay c.st Front.layDepth) matches some (.bv ..)

def BitSetScan (d : Nat) (c : Cx) (n : Nat) (b : Expr) : Prop :=
  match b.k with
  | .set (x::xs) => site c b.sp = .ok () ∧ (x::xs).length < n-1 ∧
      ∀ i e, (x::xs)[i]? = some e → AtTypeScan d c (n-2-i) e
  | _ => AtTypeScan d c n b

def ProbeScans (d : Nat) (c : Cx) (n : Nat) (a b : Expr) : Prop :=
  AtTypeScan d c n a ∧
  match b.k with
  | .range lo hi _ => AtTypeScan d c n lo ∧ AtTypeScan d c n hi
  | _ => if probeBits c a b then BitSetScan d c n b else Scanned d c n (.value b)

/-- The range shortcut scans both endpoints. Otherwise a bit-vector
operand selects the set override, which scans each literal directly. -/
theorem membershipScan {a b : Expr} (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+1) (.value (.mk (.binary .in_ a b) sp))) :
    1 < n ∧ ProbeScans d c (n-1) a b := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := bindSuccess scan
  obtain ⟨_,_,more⟩ := bindSuccess more
  have paidOff : n+1 - (if (c.wantAtRec c.unit sp).isSome then 1 else 0) - 1 = n := by
    rw [plain]; rfl
  obtain ⟨_,left,right⟩ := bindSuccess more
  erw [paidOff] at left right
  have term : AtTypeScan d c (n-1) a := left
  refine ⟨?_,term,?_⟩
  · unfold AtTypeScan at term
    obtain ⟨_,positive,_⟩ := bindSuccess term
    have nonzero : n-1 ≠ 0 := by
      intro eq
      rw [eq] at positive
      contradiction
    omega
  · split at right
    · rename_i lo hi inc eq
      rw [eq]
      obtain ⟨_,first,last⟩ := bindSuccess right
      exact ⟨first,last⟩
    · rename_i no
      split
      · rename_i l h inc eq
        exact False.elim (no l h inc eq)
      · split at right
        · rename_i bit
          rw [ite_eq_left (show probeBits c a b = true from bit)]
          generalize b = e at right ⊢
          obtain ⟨kind,pos⟩ := e
          cases kind <;> try exact right
          case set xs =>
            cases xs with
            | nil => exact right
            | cons x xs =>
              obtain ⟨_,_,more⟩ := bindSuccess right
              obtain ⟨_,checked,tail⟩ := bindSuccess more
              obtain ⟨_,loop,last⟩ := bindSuccess tail
              obtain ⟨_,each⟩ := loopSuccess loop
                (fun item => AtTypeScan d c (n-1-2-item.2) item.1) (by
                  rintro ⟨e,i⟩ z run
                  obtain ⟨_,value,done⟩ := bindSuccess run
                  cases done
                  exact ⟨value,rfl⟩)
              refine ⟨checked,?_,fun i e hit => each (e,i) (List.mem_zipIdx_iff_getElem?.mpr hit)⟩
              have paid : budget c pos (n-1-1-(x::xs).length) "literal list" = .ok () := last
              apply Nat.lt_of_sub_pos
              apply Nat.pos_of_ne_zero
              intro eq
              rw [eq] at paid
              contradiction
        · rename_i bit
          rw [ite_eq_right (show probeBits c a b ≠ true from bit)]
          exact right


/-- A named quantifier with one unit cannot pay for the block visit,
even if the syntactic name check succeeds. -/
theorem namedRoom (sum : Bool)
    (scan : Scanned (d+1) c (n+1) (.value (.mk
      (.quant (if sum then .sum else .choose) bs b) sp))) : 0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  have empty : ¬ Scanned d c 0 (.block false b) := by
    cases d with
    | zero => intro h; contradiction
    | succ d =>
      obtain ⟨xs,x,s⟩ := b
      intro run
      unfold Scanned at run
      obtain ⟨_,bad,_⟩ := bindSuccess run
      contradiction
  cases sum <;> unfold Scanned at scan
  all_goals
    obtain ⟨_,_,more⟩ := bindSuccess scan
    obtain ⟨_,_,more⟩ := bindSuccess more
    dsimp only [Expr.k,Expr.sp] at more
    split at more <;> try contradiction
    obtain ⟨_,_,tail⟩ := bindSuccess more
    have low : 0+1 - (if (c.wantAtRec c.unit sp).isSome then 1 else 0) - 1 - 1 = 0 := by omega
    erw [low] at tail
    exact empty tail

theorem mapRoom {e : Expr} (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+1) (.value (.mk (.mapOf e value bs) sp))) : 0 < n := by
  cases mapShape scan with
  | tuple _ =>
    have room := (tupleMapScan plain scan).2.1.room
    omega
  | name _ =>
    unfold Scanned at scan
    obtain ⟨_,_,more⟩ := bindSuccess scan
    obtain ⟨_,_,more⟩ := bindSuccess more
    dsimp only [Expr.k,Expr.sp] at more
    split at more <;> try contradiction
    obtain ⟨_,_,tail⟩ := bindSuccess more
    have paid : AtTypeScan d c ((n+1 - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1)
        value := tail
    simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero,
      Nat.add_sub_cancel] at paid
    apply Nat.pos_of_ne_zero
    rintro rfl
    unfold AtTypeScan at paid
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
