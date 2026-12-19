import Pipeline.Surface.Tr.Whole.Records.CheckerAliases
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRegistry

/-! F0019, #440. A call resolution is stored at the callee, not at
the expression's type slot. Track the ordinary and specialized writes
separately, including the conflict bit of the table actually read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M Res)
open BodyHistory

variable {s t u : St} {locked : Bool}

/-- Registration copies a spec out of its file. Track availability in
either place across that pass and all subsequent checker visits. -/
def available (s : St) (u : Nat) (spec : _root_.Surface.SpecItem) : Prop :=
  _root_.Surface.Item.spec spec ∈ s.units[u]!.file.items ∨
    ∃ key, s.specs.get? key = some (spec,u)

/-- The early passes can install types and constants. Only the
separate derived-field pass can change the method rows. -/
def indexes (locked : Bool) (s : St) :=
  (if locked then some (s.units,s.consts,s.names,s.genericStructs,s.genericTypes,s.plain,s.model,available s,s.atoms)
   else none, s.derived)

def target : Res → Option String
  | .fn k => some k
  | _ => none

/-- Ordinary writes may replace a resolution. On a clean history an
existing resolution keeps its dispatch target. Instance writes retain
the first entry even if there is a later conflict. -/
structure History (locked : Bool) (s t : St) : Prop where
  tables : indexes locked t = indexes locked s
  ops : t.fxOps = s.fxOps
  clean : ∀ i, t.resClash.contains i = false → s.resClash.contains i = false
  mono : ∀ i r, s.monoRes.get? i = some r → t.monoRes.get? i = some r
  instances : ∀ k v, s.monoTypes.lookup k = some v → t.monoTypes.lookup k = some v
  constants : ∀ k v, s.constTys.get? k = some v → t.constTys.get? k = some v
  ordinary : ∀ i r, s.resAt.get? i = some r → t.resClash.contains (none,i) = false →
    ∃ v, t.resAt.get? i = some v ∧ target v = target r

theorem History.atoms (h : History true s t) : t.atoms = s.atoms := by
  have eq := h.tables
  simp only [indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at eq
  exact eq.1.2.2.2.2.2.2.2.2

theorem History.derived (h : History locked s t) : t.derived = s.derived :=
  congrArg Prod.snd h.tables

theorem History.trans (a : History locked s t) (b : History locked t u) : History locked s u := by
  refine ⟨b.tables.trans a.tables,b.ops.trans a.ops,fun i h => a.clean i (b.clean i h),
    fun i r h => b.mono i r (a.mono i r h),
    fun k v h => b.instances k v (a.instances k v h),
    fun k v h => b.constants k v (a.constants k v h),?_⟩
  intro i r h clear
  obtain ⟨v,hit,eq⟩ := a.ordinary i r h (b.clean _ clear)
  obtain ⟨y,found,last⟩ := b.ordinary i v hit clear
  exact ⟨y,found,last.trans eq⟩

def owner (s : St) : Option String :=
  if s.inMono || s.synthetic then s.within else none

/-- An ordinary visit cannot create a more specific shadow. Scope is
restored even when a subcomputation crosses a declaration boundary. -/
structure Progress (locked : Bool) (s t : St) : Prop extends History locked s t where
  mode : owner t = owner s
  subst : t.tySubst = s.tySubst
  self : t.selfTy? = s.selfTy?
  other : ∀ k, owner s ≠ some k → ∀ i, t.monoRes.get? (k,i) = s.monoRes.get? (k,i)

  origins : locked = true → Registry.Keep s t

theorem Progress.trans (a : Progress locked s t) (b : Progress locked t u) : Progress locked s u :=
  ⟨a.toHistory.trans b.toHistory,b.mode.trans a.mode,b.subst.trans a.subst,b.self.trans a.self,
   (fun k off i => (b.other k (a.mode.symm ▸ off) i).trans (a.other k off i)),
   fun h => (a.origins h).trans (b.origins h)⟩

def registrations (locked : Bool) (s : St) :=
  if locked then some (s.genericImpls,s.builtinImpls,s.pending) else none

theorem sameFields (tables : indexes locked t = indexes locked s) (ops : t.fxOps = s.fxOps) (clash : t.resClash = s.resClash)
    (mono : t.monoRes = s.monoRes) (plain : t.resAt = s.resAt) (mode : owner t = owner s)
    (subst : t.tySubst = s.tySubst) (self : t.selfTy? = s.selfTy?)
    (instances : t.monoTypes = s.monoTypes) (constants : t.constTys = s.constTys)
    (sources : registrations locked t = registrations locked s) : Progress locked s t :=
  ⟨⟨tables,ops,by rw [clash]; exact fun _ => id,by rw [mono]; exact fun _ _ => id,
    by rw [instances]; exact fun _ _ => id,
    by rw [constants]; exact fun _ _ => id,
    fun _ _ h _ => ⟨_,by rw [plain,h],rfl⟩⟩,mode,subst,self,(by rw [mono]; intros; rfl),by
      rintro rfl
      obtain ⟨a,b,c⟩ := show t.genericImpls = s.genericImpls ∧ t.builtinImpls = s.builtinImpls ∧
          t.pending = s.pending from by simpa only [registrations,↓reduceIte,Option.some.injEq,
            Prod.mk.injEq] using sources
      exact .same a b c⟩

theorem Progress.refl (s) : Progress locked s s := sameFields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- A nested check can fill further slots before the outer insertion.
The initial miss protects all lookups that existed at entry. -/
theorem Progress.insert {r : St} {k v} (p : Progress locked r s)
    (miss : r.monoTypes.lookup k = none)
    (put : t.monoTypes = (k,v) :: s.monoTypes)
    (rest : Progress locked s { t with monoTypes := s.monoTypes }) :
    Progress locked r t ∧ t.monoTypes.lookup k = some v := by
  have e := p.trans rest
  refine ⟨⟨⟨e.tables,e.ops,e.clean,e.mono,?_,e.constants,e.ordinary⟩,e.mode,e.subst,e.self,e.other,fun h => (e.origins h).trans (.same rfl rfl rfl)⟩,?_⟩
  · intro i a hit
    have ne : i ≠ k := by rintro rfl; rw [miss] at hit; contradiction
    rw [put,List.lookup_cons]
    simpa [beq_eq_false_iff_ne.mpr ne] using (show s.monoTypes.lookup i = some a from e.instances _ _ hit)
  · simp [put]

/-- The lookup that protects an existing entry precedes elaboration
of the new constant's type, which can itself populate the cache. -/
theorem Progress.insertConst {r : St} {k v} (p : Progress locked r s)
    (miss : r.constTys.get? k = none)
    (put : t.constTys = s.constTys.insert k v)
    (rest : Progress locked s { t with constTys := s.constTys }) :
    Progress locked r t := by
  have e := p.trans rest
  refine ⟨⟨e.tables,e.ops,e.clean,e.mono,e.instances,?_,e.ordinary⟩,
    e.mode,e.subst,e.self,e.other,fun h => (e.origins h).trans (.same rfl rfl rfl)⟩
  intro j a hit
  have ne : k ≠ j := by rintro rfl; rw [miss] at hit; contradiction
  rw [put,Std.HashMap.get?_insert,ite_eq_right (by simpa using ne)]
  exact e.constants _ _ hit

private theorem cleanBefore {o a b c r i}
    (h : (s.afterRes o a b c r).contains i = false) : s.resClash.contains i = false := by
  cases o <;> simp only [St.afterRes] at h <;> split at h <;> simp_all

theorem unchanged {x y : Res} (h : ¬ (some x).any (· != y) = true) :
    target y = target x := by
  cases x <;> cases y <;> try rfl
  all_goals try solve | exact (h rfl).elim
  rename_i a b
  change ¬ (!(a == b)) = true at h
  simp at h
  rw [h]

theorem write {sp r} (run : (Check.noteRes sp r).run s = .ok ((),t)) : Progress locked s t := by
  unfold Check.noteRes at run
  obtain ⟨_,_,get,run⟩ := bindRun run
  cases get
  split at run
  · cases run; exact .refl _
  split at run
  · rename_i active
    split at run
    · rename_i k found
      cases run
      refine ⟨⟨rfl,rfl,fun i => cleanBefore (s := s) (o := (some k)) (a := s.cur) (b := sp.lo) (c := sp.hi) (r := r) (i := i),?_,fun _ _ h => h,fun _ _ h => h,fun _ _ h _ => ⟨_,h,rfl⟩⟩,rfl,rfl,rfl,?_,fun _ => .same rfl rfl rfl⟩
      · intro i v h
        simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at h ⊢
        split
        · rename_i ins
          have miss := Std.HashMap.getElem?_eq_none ins.2
          rw [eq_of_beq ins.1,h] at miss; contradiction
        · exact h
      · intro j off i
        have ne : k ≠ j := by rintro rfl; exact off (by simp [owner,active,found])
        simp [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,ne]
    · cases run; exact .refl _
  · cases run
    refine ⟨⟨rfl,rfl,fun i => cleanBefore (s := s) (o := none) (a := s.cur) (b := sp.lo) (c := sp.hi) (r := r) (i := i),fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,?_⟩,rfl,rfl,rfl,(fun _ _ _ => rfl),fun _ => .same rfl rfl rfl⟩
    intro i v hit clear
    by_cases e : (s.cur,sp.lo,sp.hi) = i
    · subst i
      refine ⟨r,by simp,unchanged ?_⟩
      intro bad
      simp only [St.afterRes,hit,bad,↓reduceIte] at clear; simp at clear
    · exact ⟨v,by rw [Std.HashMap.get?_insert,ite_eq_right (by simpa using e),hit],rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
