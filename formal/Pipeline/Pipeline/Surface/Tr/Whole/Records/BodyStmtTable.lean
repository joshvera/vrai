import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardLookups

/-! F0019, #440. Relate a constructor read to the exact field list
used by the scanner and the payload at that index in the target sum. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
open _root_.Surface TypedTLA
open Front (CTy lay layDepth layAll layCtors tupTy payloadTy sumTy)

variable {a : Cx} {t : CTy} {p : _root_.Surface.Path} {i n : Nat} {name : String}
  {fs : List Check.Field} {cs : List Check.Ctor} {pts : List Ty}

theorem lookupIndex (hit : a.lookupCtor t p = some (i,name,fs)) :
    ∃ rows, a.ctorInfo t = .ok rows ∧ rows[i]? = some (name,fs) := by
  unfold Cx.lookupCtor at hit
  split at hit
  · rename_i x xs h
    refine ⟨_,h,?_⟩
    simp only [Bind.bind,Option.bind,pure] at hit
    repeat' first | contradiction | (cases hit; assumption) | split at hit
  · contradiction

def payload (a : Cx) (us : List CTy) : E Ty := do
  return payloadTy (← us.mapM a.lay)

private theorem rowLayout {ts} (le : n+1 ≤ layDepth)
    (row : layAll a.st n (fs.map (·.ty)) = some ts) :
    payload a (fs.map (·.ty)) = .ok (payloadTy ts) ∧
    ∃ us, payloadTy ts = tupTy us ∧ fs.mapM (a.lay ·.ty) = .ok us ∧
      Layouts a (fs.map (·.ty)) us := by
  have small : lay a.st (n+1) (.tuple (fs.map (·.ty))) = some (payloadTy ts) := by
    rw [lay,row]; cases ts <;> rfl
  obtain ⟨us,eq,mapped,all⟩ := tupleLayout (a := a) (BodyExpr.layoutMore le small)
  refine ⟨?_,us,eq,?_,all⟩
  · rw [payload,mapped,eq]
    cases us <;> rfl
  · suffices (fs.map (·.ty)).mapM a.lay = fs.mapM (a.lay ·.ty) from this.symm.trans mapped
    clear row small mapped all
    induction fs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.mapM_cons,ih]

theorem payloads (le : n ≤ layDepth) (ok : layCtors a.st n cs = some pts) :
    (cs.map fun k => k.fields.map (·.ty)).mapM (payload a) = .ok pts ∧
    ∀ (i : Nat) (k : Check.Ctor), cs[i]? = some k → ∃ ts, pts[i]? = some (tupTy ts) ∧
      k.fields.mapM (a.lay ·.ty) = .ok ts ∧ Layouts a (k.fields.map (·.ty)) ts := by
  induction cs generalizing n pts with
  | nil => cases n <;> cases ok; exact ⟨rfl,by simp⟩
  | cons k ks more =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [layCtors] at ok
      cases row : layAll a.st n (k.fields.map (·.ty)) <;> rw [row] at ok <;> try contradiction
      cases tail : layCtors a.st n ks <;> rw [tail] at ok <;> try contradiction
      cases ok
      obtain ⟨first,ts,eq,mapped,all⟩ := rowLayout (a := a) le row
      obtain ⟨rest,items⟩ := more (by omega) tail
      refine ⟨?_,?_⟩
      · rw [List.map_cons,List.mapM_cons,first,rest]; rfl
      · intro i q atIndex
        cases i with
        | zero => cases atIndex; exact ⟨ts,congrArg some eq,mapped,all⟩
        | succ i => exact items i q atIndex

/-- The recorded index, including the singleton shortcut, determines
the payload. There is no second search by the last path component. -/
theorem tableOfLookup (clear : a.st.opaqueTys = [])
    (hit : a.lookupCtor t p = some (i,name,fs)) : Table a t p i fs := by
  obtain ⟨rows,decl,index⟩ := lookupIndex hit
  refine ⟨by rw [BodyLimits.constructorFields,hit]; rfl,?_⟩
  intro τ layout
  rw [show layDepth = (layDepth-1)+1 from rfl] at layout
  cases t <;> try contradiction
  case option t =>
    rw [lay] at layout
    cases h : lay a.st (layDepth-1) t <;> rw [h] at layout <;> try contradiction
    rename_i σ
    cases layout
    cases decl
    have full := BodyExpr.layoutMore (Nat.sub_le ..) h
    have arg : a.lay t = .ok σ := by rw [Cx.lay,full]; rfl
    have list : ctorOf a (.option t) p = .ok (some (i,fs,[.bool,σ])) := by
      rw [ctorOf,hit]
      simp only [Cx.payloadTys,Cx.ctors,Bind.bind,Except.bind,List.mapM_cons,List.mapM_nil,arg,
        pure,Except.pure]
      rfl
    match i with
    | 0 =>
      cases index
      exact ⟨_,[],list,rfl,rfl,rfl,by intro i t h; cases h⟩
    | 1 =>
      cases index
      refine ⟨_,[σ],list,rfl,rfl,?_,?_⟩
      · simp only [List.mapM_cons,List.mapM_nil,arg]; rfl
      · intro i u found
        cases i with
        | zero => cases found; exact ⟨σ,rfl,full⟩
        | succ j => change ([] : List CTy)[j]? = _ at found; contradiction
    | _+2 => contradiction
  case def_ id =>
    rw [lay] at layout
    simp only [clear,List.contains_nil,Bool.false_eq_true,↓reduceIte] at layout
    cases h : a.st.types[id]? <;> rw [h] at layout <;> try contradiction
    rename_i item
    obtain ⟨key,k⟩ := item
    simp only [Cx.ctorInfo,h] at decl
    cases k <;> try contradiction
    rename_i cs
    cases decl
    simp only [Bind.bind,Option.bind] at layout
    cases found : layCtors a.st (layDepth-1) cs <;> rw [found] at layout <;> try contradiction
    cases layout
    rw [List.getElem?_map] at index
    obtain ⟨k,site,eq⟩ := Option.map_eq_some_iff.mp index
    cases eq
    obtain ⟨map,all⟩ := payloads (a := a) (Nat.sub_le ..) found
    obtain ⟨ts,atTag,fields,items⟩ := all i k site
    refine ⟨_,ts,?_,rfl,atTag,fields,items⟩
    rw [ctorOf,hit]
    simp only [Cx.payloadTys,Cx.ctors,h,pure_bind]
    unfold payload at map
    rw [map]
    rfl

/-- The view shared by the checker query and the optional final table.
The checker reads the default declaration outside the array. -/
def variants (s : Check.St) : CTy → Option (List Check.Ctor)
  | .option t => some [⟨"None",[]⟩,⟨"Some",[⟨"0",t⟩]⟩]
  | .def_ id => match s.types[id]!.kind with
    | .variant cs => some cs
    | _ => none
  | _ => none

theorem variantRun (s : Check.St) (t : CTy) :
    (Check.variantCtors t).run s = .ok (variants s t,s) := by
  cases t <;> try rfl
  case def_ id =>
    simp only [Check.variantCtors,Check.defOf,StateT.run_bind,StateT.run_get,pure_bind,
      StateT.run_pure,variants]
    cases h : s.types[id]!.kind <;> rfl

def rows (cs : List Check.Ctor) := cs.map fun k => (k.name,k.fields)

theorem ctorInfo (a : Cx) (t : CTy) :
    a.ctorInfo t = match variants a.st t with
      | some cs => .ok (rows cs)
      | none => .error "translator: not a variant" := by
  cases t <;> try rfl
  case def_ id =>
    simp only [Cx.ctorInfo,variants]
    by_cases h : id < a.st.types.size
    · rw [getElem!_pos a.st.types id h,Array.getElem?_eq_getElem h]
      obtain ⟨_,k⟩ := a.st.types[id]
      cases k <;> rfl
    · rw [getElem!_neg a.st.types id h,Array.getElem?_eq_none (Nat.le_of_not_lt h)]
      rfl

abbrev replay (a : Cx) : Check.St := { a.st with cur := a.unit }

/-- For a singleton, scopedPath never crosses a use. The expected
type therefore wins before any global constructor of the same name. -/
theorem preferred {s : Check.St} {x : Ident} {sp : Span}
    (decl : variants s t = some cs) (first : cs.findIdx? (·.name == x.text) = some i) (d : Nat) :
    (Check.resolveCtorAt (d+1) ⟨[x],sp⟩ (some t)).run s = .ok (some (t,i),s) := by
  rw [Check.resolveCtorAt.eq_def,StateT.run_bind]
  have scopeRun : (Check.scopedPath ⟨[x],sp⟩).run s = .ok ((s.cur,[x]),s) := by
    unfold Check.scopedPath
    simp only [StateT.run_bind,StateT.run_get,pure_bind]
    rw [Check.scopedPath.go.eq_def]
    rfl
  simp only [scopeRun,BodyHistory.okBind,StateT.run_bind,StateT.run_get,StateT.run_pure,
    pure_bind,variantRun,decl,first]
  rfl

private def direct (cs : List Check.Ctor) (p : _root_.Surface.Path) : Option Nat :=
  match p.segments with
  | [x] => cs.findIdx? (·.name == x.text)
  | _ => none

private theorem singleton {s : Check.St}
    (decl : variants s t = some cs) (first : direct cs p = some i) :
    (Check.resolveCtor p (some t)).run s = .ok (some (t,i),s) := by
  obtain ⟨xs,sp⟩ := p
  unfold direct at first
  dsimp only at first
  split at first
  · exact preferred decl first (checkDepth-1)
  · contradiction

private theorem lookupRule {k : Check.Ctor} {ks : List Check.Ctor}
    (decl : variants a.st t = some (k::ks)) :
    a.lookupCtor t p = (do
      if let some i := direct (k::ks) p then return (i, ← (rows (k::ks))[i]?)
      guard (a.unit < a.st.units.size)
      let .ok (some (owner,i),_) := (Check.resolveCtor p (some t)).run (replay a) | none
      guard (owner == t)
      return (i, ← (rows (k::ks))[i]?)) := by
  rw [Cx.lookupCtor,ctorInfo,decl]
  have index (x : Ident) : ((k.name,k.fields) :: rows ks).findIdx? (·.1 == x.text) =
      (k::ks).findIdx? (·.name == x.text) := by
    change (rows (k::ks)).findIdx? _ = _
    rw [rows,List.findIdx?_map]; rfl
  simp only [direct,show rows (k::ks) = (k.name,k.fields) :: rows ks from rfl,index]
  generalize p.segments = ps
  match ps with
  | [] | [_] | _::_::_ => rfl

/-- Read the requested tag from the checker. The owner check is
essential for a global name that belongs to a different variant. -/
def resolved (s : Check.St) (t : CTy) (p : _root_.Surface.Path) :
    Option (Nat × String × List Check.Field) := do
  let cs ← variants s t
  let .ok (some (owner,i),_) := (Check.resolveCtor p (some t)).run s | none
  guard (owner == t)
  return (i, ← (rows cs)[i]?)

theorem replayVariants (a : Cx) (t : CTy) : variants (replay a) t = variants a.st t := by
  cases t <;> rfl

/-- Extensional agreement at every valid unit, for every path, whether
the checker finds the name, misses it or reports an ambiguity. -/
theorem lookupAgreement (a : Cx) (unit : a.unit < a.st.units.size) (t : CTy)
    (p : _root_.Surface.Path) : a.lookupCtor t p = resolved (replay a) t p := by
  rw [resolved,replayVariants]
  cases decl : variants a.st t with
  | none => rw [Cx.lookupCtor,ctorInfo,decl]; rfl
  | some cs =>
    cases cs with
    | nil =>
      rw [Cx.lookupCtor,ctorInfo,decl]
      simp only [rows,List.map_nil,Bind.bind,Option.bind,pure]
      repeat' first | rfl | split | simp only [List.getElem?_nil,Option.bind_eq_bind]
    | cons k ks =>
      rw [lookupRule decl]
      cases first : direct (k::ks) p with
      | none => simp [unit,guard]
      | some j =>
        have hit := singleton (s := replay a) ((replayVariants a t).trans decl) first
        simp [hit,guard]

theorem tableOfResolution (clear : a.st.opaqueTys = []) (unit : a.unit < a.st.units.size)
    {u : Check.St} {k : Check.Ctor} (decl : variants a.st t = some cs)
    (hit : (Check.resolveCtor p (some t)).run (replay a) = .ok (some (t,i),u))
    (slot : cs[i]? = some k) : Table a t p i k.fields := by
  apply tableOfLookup (name := k.name) clear
  rw [lookupAgreement _ unit]
  simp [resolved,replayVariants,decl,hit,guard,rows,slot]

theorem preferredTable {x : Ident} {sp : Span} {k : Check.Ctor}
    (clear : a.st.opaqueTys = []) (unit : a.unit < a.st.units.size)
    (decl : variants a.st t = some cs) (first : cs.findIdx? (·.name == x.text) = some i)
    (slot : cs[i]? = some k) : Table a t ⟨[x],sp⟩ i k.fields :=
  tableOfResolution clear unit decl
    (preferred ((replayVariants a t).trans decl) first (checkDepth-1)) slot

namespace Observed

variable {s : Span} {role : Check.PatternRole} {d : Nat}

private theorem tyBEq (x y : Check.Ty) : Check.instBEqTy.beq x y = true ↔ x = y :=
  Check.Ty.beq_iff_eq x y

local instance : LawfulBEq Check.PatternRole where
  rfl := by intro x; cases x <;> simp [BEq.beq,Check.instBEqPatternRole.beq,tyBEq] <;> grind
  eq_of_beq := by
    intro x y
    cases x <;> cases y <;> simp [BEq.beq,Check.instBEqPatternRole.beq,tyBEq] <;> grind

/-- The scanner selects a specialized observation before falling
back to the ordinary one, independently of the other recordings. -/
def read (a : Cx) (s : Span) :=
  (a.st.patternRoles.get? (some a.key,a.unit,s.lo,s.hi)).orElse fun _ =>
    a.st.patternRoles.get? (none,a.unit,s.lo,s.hi)

theorem roleAt (ok : BodyLimits.roleAgrees a s t role = true) :
    read a s = some (t,role) := eq_of_beq ok

theorem path (ok : BodyLimits.replayPattern a (d+1) t (.mk (.path p) s) = none) :
    read a s = some (t,match a.lookupCtor t p with
      | some (i,_,_) => .ctor t i
      | none => .binding) := by
  rw [BodyLimits.replayPattern] at ok
  apply roleAt
  dsimp only at ok
  split at ok <;> rename_i h <;> rw [h] <;> split at ok <;> first | assumption | contradiction

theorem binding (ok : BodyLimits.replayPattern a (d+1) t (.mk (.path p) s) = none)
    (seen : read a s = some (t,.binding)) :
    a.lookupCtor t p = none ∧ ctorOf a t p = .ok none := by
  have same := (path ok).symm.trans seen
  cases hit : a.lookupCtor t p with
  | none => exact ⟨rfl,by rw [ctorOf,hit]; rfl⟩
  | some row => simp [hit] at same

theorem constructor (ok : BodyLimits.replayPattern a (d+1) t (.mk (.path p) s) = none)
    (seen : read a s = some (t,.ctor t i)) (clear : a.st.opaqueTys = []) :
    ∃ name fs, a.lookupCtor t p = some (i,name,fs) ∧ Table a t p i fs := by
  have same := (path ok).symm.trans seen
  cases hit : a.lookupCtor t p with
  | none => simp [hit] at same
  | some row =>
    obtain ⟨j,name,fs⟩ := row
    simp [hit] at same
    subst j
    exact ⟨name,fs,rfl,tableOfLookup clear hit⟩

variable {b : Check.St}

/-- A first observation becomes the selected role in either mode.
The no-shadow condition is checked at the incoming state. -/
theorem first (active : b.record = true) (unit : b.cur = a.unit)
    (owner : b.within = some a.key)
    (empty : read { a with st := b } s = none) :
    read { a with st := { b with patternRoles := b.observePattern s t role } } s =
      some (t,role) := by
  have special : b.patternRoles[(some a.key,a.unit,s.lo,s.hi)]? = none := by
    simp only [read,Std.HashMap.get?_eq_getElem?,Option.orElse] at empty
    split at empty <;> first | assumption | contradiction
  have ordinary : b.patternRoles[((none : Option String),a.unit,s.lo,s.hi)]? = none := by
    simpa only [read,Std.HashMap.get?_eq_getElem?,special,Option.orElse] using empty
  cases mode : b.inMono || b.synthetic <;>
    simp only [read,Check.St.observePattern,active,mode,unit,owner,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] <;>
    simp [Std.HashMap.mem_iff_isSome_getElem?,special,ordinary]

/-- Insertion never replaces an observation at the same recording key. -/
theorem retains {k prior} (old : b.patternRoles.get? k = some prior) :
    (b.observePattern s t role).get? k = some prior := by
  rw [Std.HashMap.get?_eq_getElem?] at old ⊢
  unfold Check.St.observePattern
  split
  · exact old
  generalize (if b.inMono || b.synthetic then b.within else none) = key
  rw [Std.HashMap.getElem?_insertIfNew]
  split
  · rename_i fresh
    have mem : k ∈ b.patternRoles := by simp [Std.HashMap.mem_iff_isSome_getElem?,old]
    simp only [beq_iff_eq] at fresh
    grind
  · exact old

/-- A later ordinary write cannot mask a specialized role. For an
ordinary observation only a new specialized key could mask it. -/
theorem selected {prior} {pos : Span}
    (hit : read { a with st := b } s = some prior)
    (unmasked : b.patternRoles.get? (some a.key,a.unit,s.lo,s.hi) = none →
      (b.observePattern pos t role).get? (some a.key,a.unit,s.lo,s.hi) = none) :
    read { a with st := { b with patternRoles := b.observePattern pos t role } } s =
      some prior := by
  cases key : b.patternRoles.get? (some a.key,a.unit,s.lo,s.hi) with
  | none =>
    simp only [read,key,Option.orElse] at hit
    simpa only [read,unmasked key,Option.orElse] using retains (s := pos) (t := t) (role := role) hit
  | some old =>
    have kept := retains (s := pos) (t := t) (role := role) key
    simp only [read,key,Option.orElse] at hit
    simpa only [read,kept,Option.orElse] using hit

end Observed

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
