import Pipeline.Surface.Tr.Whole.Records.BodyLimits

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

/-- The remaining history obligation concerns the interval after this
write. Steps outside notePat may add conflicts in any table. -/
inductive PatternTrail : St → St → Prop where
  | other {s z : St} (plain : z.patTy = s.patTy) (mono : z.monoPat = s.monoPat)
      (keep : ∀ k, s.typeClash.contains k = true → z.typeClash.contains k = true) :
      PatternTrail s z
  | note {s z : St} {p a} (run : (Check.notePat p a).run s = .ok ((),z)) : PatternTrail s z
  | trans {s m z : St} (left : PatternTrail s m) (right : PatternTrail m z) : PatternTrail s z

theorem PatternTrail.refl (s : St) : PatternTrail s s := .other rfl rfl (fun _ h => h)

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
    (record : m.record = true) (owner : m.within = some f) :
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
      change s.within = some f at owner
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
      exact False.elim (missing _ owner)
  · rename_i plain
    cases note
    exact ⟨t,by simp [table,plain,stored],.inl rfl⟩

/-- Only the ordinary case needs a separate absence fact. A specialized
write supplies its own presence, even when a later visit disagrees. -/
theorem patternLookup (note : (Check.notePat sp t).run s = .ok ((),m))
    (record : m.record = true) (unit : m.cur = c.unit) (owner : m.within = some c.key)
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
    (step : ∀ x b y, f x b = .ok y → P x ∧ ∃ u, y = .yield u) :
    ∀ x ∈ xs, P x := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨y,head,rest⟩ := bindSuccess ok
    obtain ⟨h,u,rfl⟩ := step _ _ _ head
    exact List.forall_mem_cons.mpr ⟨h,ih rest⟩

/-- The suffix index is significant even for equal binders. For a
non-sequence domain there is no successful early exit from the loop. -/
def BinderScan (a : ScanCx) (visit : ValueVisit) (n : Nat) (b : Binder) : Prop :=
  match b with
  | .mk p dom _ =>
    0 < n ∧ typeSite a p.sp .pattern = .ok () ∧
    (∃ t, a.patTyRec a.unit p.sp = some t ∧ layout a p.sp t = .ok () ∧
      (simple p = none → pattern a true (n-1) t p = .ok ())) ∧
    (∀ e, dom = .in_ e → visit a (n-2) e = .ok ()) ∧
    ∀ te, dom = .type te → 4 ≤ n

set_option maxHeartbeats 1400000 in
theorem domainScans {done : Bool} (other : (mode == .sequence) = false)
    (scan : domains visit a fuel mode bs = .ok done) :
    ∀ pair ∈ bs.zipIdx, BinderScan a visit (fuel-pair.2) pair.1 := by
  unfold domains at scan
  obtain ⟨last,loop,_⟩ := bindSuccess scan
  refine loopSuccess loop _ ?_
  rintro ⟨⟨p,d,s⟩,j⟩ b y head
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
          ∀ te, d = .type te → 4 ≤ fuel-j := by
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
      have typed : ∀ te, d = .type te → 4 ≤ fuel-j := by
        intro te eq
        subst d
        have h := more
        generalize fuel-j = q at h ⊢
        match q with
        | 0 | 1 | 2 | 3 => contradiction
        | _+4 => omega
      cases d <;> simp only [Bind.bind,Except.bind,pure,Except.pure] at more
      all_goals repeat' first | contradiction | split at more
      all_goals
        cases more
        refine ⟨⟨?_,typed⟩,_,rfl⟩
        intro e eq
        cases eq <;> assumption
  · contradiction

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

/-- The residual block is visited even when the binder list is empty.
Its positive budget pays for the last quantifier dispatch. -/
structure BooleanScan (c : Cx) (n d : Nat) (bs : List Binder) (b : Block) : Prop where
  room : bs.length < n-2
  body : Scanned d c (n-1-bs.length-2) (.block false b)
  entries : ∃ (a : ScanCx) (v : ValueVisit) (done : Bool), a.toCx = c ∧
    domains v a (n-1) .set bs = .ok done ∧
    ∀ j e, v a j e = .ok () → Scanned d c j (.value e)

private theorem scanResult {done : Bool}
    (plain : c.wantAtRec c.unit sp = none)
    (run : domains visit a ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1)
      .set bs = .ok done)
    (same : a.toCx = c)
    (child : ∀ j e, visit a j e = .ok () → Scanned d c j (.value e))
    (tail : Scanned d c ((n - if (c.wantAtRec c.unit sp).isSome then 1 else 0)-1-bs.length-2)
      (.block false b)) : BooleanScan c n d bs b := by
  simp only [plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at run tail
  refine ⟨?_,tail,_,_,_,same,run,child⟩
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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
