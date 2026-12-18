import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfLayouts

/-! F0019, #440. The conditional join writes the same type at each
nested span. Ordinary writes replace a slot. A specialized write
retains the first type and records any disagreement. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyLayout.Conditions (close)

variable {b z : St} {c : Cx} {s p : Span} {t : Check.Ty}

local instance : LawfulBEq Check.TypeSite where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro a b; cases a <;> cases b <;> intro h <;> first | rfl | contradiction

def Agrees (b : St) (key : String) (s : Span) :=
  (b.inMono || b.synthetic) = true →
    b.within = some key ∧ (b.monoTy.contains (key,b.cur,s.lo,s.hi) = true →
      b.typeClash.contains (.expression,some key,b.cur,s.lo,s.hi) = false)

def Written (z : St) (s : Span) (t : Check.Ty) :=
  ∀ key, Agrees z key s → TypeWrite.slot z key s = some t

private def stamp (t : Check.Ty) (p : Span) (_ : Unit) : Check.M (ForInStep Unit) := do
  let b ← get
  if b.inMono || b.synthetic then
    if let some k := b.within then
      set { b with monoTy := b.monoTy.insertIfNew (k,b.cur,p.lo,p.hi) t,
                   typeClash := b.afterType .expression (some k) p t }
  else
    set { b with tyAt := b.tyAt.insert (b.cur,p.lo,p.hi) t,
                 typeClash := b.afterType .expression none p t }
  pure (.yield ())

private theorem monoHit {key : String}
    (free : (b.afterType .expression (some key) p t).contains
      (.expression,some key,b.cur,p.lo,p.hi) = false) :
    (b.monoTy.insertIfNew (key,b.cur,p.lo,p.hi) t).get? (key,b.cur,p.lo,p.hi) = some t := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew]
  cases old : b.monoTy[(key,b.cur,p.lo,p.hi)]? with
  | none => simp [Std.HashMap.mem_iff_isSome_getElem?,old]
  | some y =>
    have same : y = t := by
      apply Classical.byContradiction
      intro ne
      simp [St.afterType,Std.HashMap.get?_eq_getElem?,old,ne] at free
    subst y
    simp

private theorem stampWrite {step}
    (run : (stamp t p ()).run b = .ok (step,z)) :
    step = .yield () ∧ (s = p ∨ Written b s t → Written z s t) := by
  simp only [stamp,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · rename_i mono
    split at run
    · rename_i k owner
      cases run
      refine ⟨rfl,?_⟩
      intro prev key clean
      obtain ⟨within,free⟩ := clean mono
      change b.within = some key at within
      cases owner.symm.trans within
      simp only [TypeWrite.slot,mono,↓reduceIte]
      by_cases eq : s = p
      · subst s
        apply monoHit
        apply free
        simp
      · have clear : b.monoTy.contains (k,b.cur,s.lo,s.hi) = true →
            b.typeClash.contains (.expression,some k,b.cur,s.lo,s.hi) = false := by
          intro present
          specialize free (by simp [present])
          change (b.afterType .expression (some k) p t).contains
            (.expression,some k,b.cur,s.lo,s.hi) = false at free
          simp only [St.afterType] at free
          split at free
          · rw [Std.HashSet.contains_insert] at free
            exact (Bool.or_eq_false_iff.mp free).2
          · exact free
        have old := prev.resolve_left eq k (fun _ => ⟨owner,clear⟩)
        simp only [TypeWrite.slot,mono,↓reduceIte,Std.HashMap.get?_eq_getElem?] at old
        have ne : (k,b.cur,p.lo,p.hi) ≠ (k,b.cur,s.lo,s.hi) := by
          intro same
          cases s; cases p; cases same; exact eq rfl
        simp [Std.HashMap.getElem?_insertIfNew,ne,old]
    · rename_i missing
      cases run
      exact ⟨rfl,fun _ key clean => (missing key (clean mono).1).elim⟩
  · rename_i plain
    cases run
    refine ⟨rfl,?_⟩
    intro prev key _
    simp only [TypeWrite.slot,plain]
    by_cases eq : s = p
    · subst s; simp
    have old := prev.resolve_left eq key (fun on => (plain on).elim)
    have ne : (b.cur,p.lo,p.hi) ≠ (b.cur,s.lo,s.hi) := by
      intro same
      cases s; cases p; cases same; exact eq rfl
    simpa [TypeWrite.slot,plain,Std.HashMap.getElem?_insert,ne] using old

private theorem stamps {sites : List Span}
    (run : (forIn sites () (stamp t)).run b = .ok ((),z))
    (hit : s ∈ sites ∨ Written b s t) : Written z s t := by
  induction sites generalizing b with
  | nil => cases run; exact hit.resolve_left (by simp)
  | cons p ps ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step,_,head,tail⟩ := bindRun run
    obtain ⟨rfl,write⟩ := stampWrite (s := s) head
    apply ih tail
    rcases hit with h | old
    · rcases List.mem_cons.mp h with eq | later
      · exact .inr (write (.inl eq))
      · exact .inl later
    · exact .inr (write (.inr old))

theorem closeWrites {sites : Array Span} {first : Option Check.Ty} {vs : Array (Option V)}
    {last y : V} (run : (close sites first vs last).run b = .ok (y,z))
    (record : z.record = true) (mem : s ∈ sites.toList) : Written z s y.ty := by
  unfold close at run
  cases first
  all_goals
    obtain ⟨ty,_,_,more⟩ := bindRun run
    obtain ⟨_,_,get,post⟩ := bindRun more
    cases get
    dsimp only at post
    split at post
    · obtain ⟨⟨⟩,_,loop,ret⟩ := bindRun post
      cases ret
      rw [← Array.forIn_toList] at loop
      exact stamps (t := ty) loop (.inl mem)
    · cases post
      contradiction

/-- The suffix only has to transport writes and their conflict flags.
The scan discharges absence of a conflict. -/
def Retained (c : Cx) (z : St) (s : Span) : Prop :=
  let k := (c.unit,s.lo,s.hi)
  if z.inMono || z.synthetic then
    c.st.monoTy.get? (c.key,k) = z.monoTy.get? (c.key,k) ∧
    (z.typeClash.contains (.expression,some c.key,k) = true →
      c.st.typeClash.contains (.expression,some c.key,k) = true)
  else c.tyAtRec c.unit s = z.tyAt.get? k

theorem Retained.read {σ : TypedTLA.Ty} (keep : Retained c z s) (write : Written z s t)
    (unit : z.cur = c.unit) (owner : z.within = some c.key)
    (scan : BodyLimits.site (scanCx { c with met := none }) s = .ok ())
    (layout : Front.lay c.st Front.layDepth t = some σ) : c.tyAt s = .ok σ := by
  apply markedRead (c := c) (mark := c.met)
  unfold BodyExpr.NumericRead
  have hit : c.tyAtRec c.unit s = some t := by
    unfold Retained at keep
    dsimp only at keep
    split at keep
    · rename_i mode
      obtain ⟨same,carry⟩ := keep
      have valid : Agrees z c.key s := by
        intro _
        refine ⟨owner,?_⟩
        rw [unit]
        intro present
        apply Bool.eq_false_iff.mpr
        intro bad
        have used : c.st.monoTy.contains (c.key,c.unit,s.lo,s.hi) = true := by
          rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,same]
          simpa only [Std.HashMap.contains_eq_isSome_getElem?,Std.HashMap.get?_eq_getElem?] using present
        unfold BodyLimits.site at scan
        obtain ⟨_,site,_⟩ := BodyLimits.splitRun scan
        apply BodyLayout.TypeConflict.excluded site
        change BodyLayout.TypeConflict c s .expression
        simp only [BodyLayout.TypeConflict,used,↓reduceIte]
        exact carry bad
      have found := write _ valid
      rw [TypeWrite.slot,ite_eq_left mode,unit] at found
      rw [Cx.tyAtRec,same,found]
      rfl
    · rename_i mode
      have found := write c.key (fun h => (mode h).elim)
      rw [TypeWrite.slot,ite_eq_right mode,unit] at found
      exact keep.trans found
  rw [hit]
  exact layout

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
