import Pipeline.Surface.Tr.Whole.Records.BodyIfChain

/-! F0019, #440. A conditional may check a then-block or its last
alternative before the first test. Account for that visit exactly once. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory
open BodyLimits (ScanCx)
namespace Conditions

inductive Part where
  | expr (x : Expr)
  | block (t : _root_.Surface.Block)

def Part.run (d : Nat) (w : Option Check.Ty) : Part → M V
  | .expr x => Check.exprAt d x w
  | .block t => Check.blockAt d t w

inductive Visits : St → List Part → St → Prop where
  | nil {s} : Visits s [] s
  | cons {b p w d v a ps z}
      (run : (Part.run d w p).run b = .ok (v,a)) (dest : Index.Good (Index.extent b) w)
      (rest : Visits a ps z) : Visits b (p :: ps) z

def parts (rows : List Row) := rows.flatMap fun r => [Part.expr r.1,Part.block r.2]

def pending (rows : Array Row) (vs : Array (Option V)) (is : List Nat) : List Part :=
  is.flatMap fun i => .expr rows[i]!.1 ::
    (if vs[i]!.isNone then [.block rows[i]!.2] else [])

def empty (rows : Array Row) := rows.map fun _ => (none : Option V)

variable {b z : St} {rows : Array Row} {d i : Nat} {v : V}
  {is : List Nat} {vs : Array (Option V)}

private theorem unchanged (miss : i ∉ is) (bound : ∀ j ∈ is, j < vs.size) :
    pending rows (vs.set! i (some v)) is = pending rows vs is := by
  unfold pending
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  have lt := bound j mem
  have ne : i ≠ j := fun eq => miss (eq.symm ▸ mem)
  simp [lt,ne]

private theorem allPending (bound : ∀ j ∈ is, j < rows.size) :
    pending rows (empty rows) is = parts (is.map fun i => rows[i]!) := by
  unfold pending parts
  rw [List.flatMap_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  have lt := bound j mem
  simp [empty,lt]

private theorem rowList (rows : Array Row) :
    (List.range rows.size).map (fun i => rows[i]!) = rows.toList := by
  apply List.ext_getElem (by simp)
  intro i h lt
  simp
  exact getElem!_pos rows i (by simpa using lt)

private theorem seed (hit : i ∈ is) (unique : is.Nodup) (bound : ∀ j ∈ is, j < rows.size) :
    (pending rows (empty rows) is).Perm
      (.block rows[i]!.2 :: pending rows ((empty rows).set! i (some v)) is) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    have lt := bound _ List.mem_cons_self
    have rest := fun k h => bound k (List.mem_cons_of_mem _ h)
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    have free : (empty rows)[j]! = none := by
      rw [getElem!_pos _ _ (by simpa [empty] using lt)]
      simp [empty]
    simp only [pending,List.flatMap_cons,free,Option.isNone_none,↓reduceIte]
    rcases List.mem_cons.mp hit with rfl | later
    · have eq := unchanged (rows := rows) (vs := empty rows) (v := v) miss
        (fun k h => by simpa [empty] using rest k h)
      unfold pending at eq
      rw [eq]
      simp [empty,lt]
      exact List.Perm.swap _ _ _
    · have ne : i ≠ j := fun eq => miss (eq ▸ later)
      have same : ((empty rows).set! i (some v))[j]! = none := by
        simp [empty,lt,ne]
      rw [same]
      exact (List.Perm.append_left [Part.expr rows[j]!.1,.block rows[j]!.2]
        (ih later nd rest)).trans (List.perm_middle (l₁ := [Part.expr rows[j]!.1,.block rows[j]!.2]))

theorem loopVisits {acc out : Acc} {u : St} {after : List Part}
    (run : (loop d rows is acc).run b = .ok (out,u))
    (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) acc.1)
    (bound : ∀ j ∈ is, j < acc.2.2.size) (nodup : is.Nodup)
    (next : Index.Good (Index.extent u) out.1 → Visits u after z) :
    Visits b (pending rows acc.2.2 is ++ after) z := by
  induction is generalizing b acc with
  | nil => cases run; exact next dest
  | cons i is ih =>
    unfold loop at run
    rw [List.forIn_cons] at run
    obtain ⟨_,_,row,rest⟩ := bindRun run
    obtain ⟨_,a,test,branch⟩ := bindRun row
    have bool : Index.Good (Index.extent b) (some Check.Ty.bool) :=
      Index.Good.some (Index.Nominal.scalar (by trivial))
    obtain ⟨le,mid,_⟩ := (Index.step d).exprAt _ _ bool (Index.Extent.refl _) valid test
    have keep := Index.Bound.more le dest
    have shorter := fun j h => bound j (List.mem_cons_of_mem _ h)
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nodup
    rw [show pending rows acc.2.2 (i :: is) = Part.expr rows[i]!.1 ::
      ((if acc.2.2[i]!.isNone then [Part.block rows[i]!.2] else []) ++
        pending rows acc.2.2 is) from rfl]
    refine .cons (p := .expr rows[i]!.1) (d := d) (v := _) (a := a) test bool ?_
    split at branch
    · rename_i absent
      simp only [absent,↓reduceIte,List.cons_append,List.nil_append]
      obtain ⟨v,m,thenRun,done⟩ := bindRun branch
      obtain ⟨more,endValid,ty⟩ := (Index.step d).blockAt _ _ keep (Index.Extent.refl _) mid thenRun
      refine .cons (p := .block rows[i]!.2) (d := d) (v := v) (a := m) thenRun keep ?_
      rw [← unchanged (v := v) miss shorter]
      split at done
      · cases done
        exact ih rest endValid (Index.Good.some (Index.Good.siblingTy (Index.Good.val ty)))
          (by simpa using shorter) nd
      · cases done
        exact ih rest endValid (Index.Bound.more more keep) (by simpa using shorter) nd
    · rename_i present
      cases branch
      simp only [present]
      exact ih rest mid keep shorter nd

variable {sites : Array Span} {last : Expr} {prior : Option V} {acc : Acc}
  {c : ScanCx} {root : Expr} {w : Option Check.Ty}

/-- Only the checker writes for nested conditionals remain. -/
def Closing (sites : Array Span) (b z : St) :=
  ∃ first thens last out, (close sites first thens last).run b = .ok (out,z)

private theorem done {endState : St}
    (run : (complete d rows sites last acc prior).run b = .ok (v,endState))
    (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) acc.1)
    (size : acc.2.2.size = rows.size) :
    ∃ u, Visits b (pending rows acc.2.2 (List.range rows.size) ++
      (if prior.isNone then [Part.expr last] else [])) u ∧ Closing sites u endState := by
  unfold complete at run
  obtain ⟨out,a,loopRun,rest⟩ := bindRun run
  have bound : ∀ i ∈ List.range rows.size, i < acc.2.2.size :=
    fun i h => size.symm ▸ List.mem_range.mp h
  cases prior with
  | none =>
    obtain ⟨_,_,finalRun,post⟩ := bindRun rest
    exact ⟨_,loopVisits loopRun valid dest bound List.nodup_range
      (fun ty => .cons (p := .expr last) (d := d) finalRun ty .nil),_,_,_,_,post⟩
  | some t =>
    obtain ⟨_,_,skip,post⟩ := bindRun rest
    cases skip
    exact ⟨_,loopVisits loopRun valid dest bound List.nodup_range (fun _ => .nil),_,_,_,_,post⟩

def Scheduled (c : ScanCx) (z : St) (root : Expr) (rows : Array Row)
    (sites : Array Span) (last : Expr) :=
  ∃ a u order, Operand.Region c a z root false ∧
    (parts rows.toList ++ [Part.expr last]).Perm order ∧ Visits a order u ∧ Closing sites u z

/-- Context probes precede the first scheduled visit. Keep their
actual endpoints so two runs can start inference in different rows. -/
inductive Probes (start : St) : St → Prop where
  | nil (valid : Index.State (Index.extent start) start) : Probes start start
  | more {b a x test} (prior : Probes start b)
      (probe : (Check.needsContext x).run b = .ok (test,a)) : Probes start a

variable {start : St}

theorem Probes.valid (probes : Probes start b) : Index.State (Index.extent b) b := by
  induction probes with
  | nil h => exact h
  | more _ run ih => exact (Index.Safe.needsContext _ (Index.Extent.refl _) ih run).2.1

theorem Probes.region (probes : Probes start b) (reg : Operand.Region c start z root false) :
    Operand.Region c b z root false := by
  induction probes with
  | nil => exact reg
  | more _ run ih => exact ih.afterContext run

def Ordered (start z : St) (rows : Array Row) (sites : Array Span) (last : Expr) :=
  ∃ a u order, Probes start a ∧
    (parts rows.toList ++ [Part.expr last]).Perm order ∧ Visits a order u ∧ Closing sites u z

private theorem plain (reg : Probes start b)
    (good : Index.Good (Index.extent b) w)
    (run : (complete d rows sites last (w,none,empty rows) none).run b = .ok (v,z)) :
    Ordered start z rows sites last := by
  obtain ⟨_,order,post⟩ := done run reg.valid good (by simp [empty])
  dsimp only at order
  rw [allPending (fun _ h => List.mem_range.mp h),rowList] at order
  exact ⟨_,_,_,reg,.refl _,order,post⟩

private theorem find {found a} (reg : Probes start b)
    (run : (is.findM? (infer rows)).run b = .ok (found,a)) :
    Probes start a ∧ ∀ i, found = some i → i ∈ is := by
  induction is generalizing b with
  | nil => cases run; exact ⟨reg,by intro _ eq; contradiction⟩
  | cons i is ih =>
    rw [List.findM?] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,read,done⟩ := bindRun head
    cases done
    have next := reg.more read
    split at rest
    · cases rest
      exact ⟨next,by intro j h; cases h; exact List.mem_cons_self⟩
    obtain ⟨last,mem⟩ := ih next rest
    exact ⟨last,fun j h => List.mem_cons_of_mem _ (mem j h)⟩

theorem arrange (reg : Probes start b) (good : Index.Good (Index.extent b) w)
    (run : (check d rows sites last w).run b = .ok (v,z)) : Ordered start z rows sites last := by
  unfold check at run
  obtain ⟨_,a,probe,rest⟩ := bindRun run
  have start := reg.more probe
  have bound : ∀ i ∈ List.range rows.size, i < rows.size := fun _ h => List.mem_range.mp h
  split at rest
  · rename_i inferTest
    obtain ⟨found,_,seek,rest⟩ := bindRun rest
    obtain ⟨mid,mem⟩ := find start seek
    cases found with
    | some i =>
      obtain ⟨val,_,early,rest⟩ := bindRun rest
      obtain ⟨_,valid,ty⟩ := (Index.step d).blockAt _ _ Index.Good.none
        (Index.Extent.refl _) mid.valid early
      obtain ⟨_,order,post⟩ := done rest valid
        (Index.Good.some (Index.Good.siblingTy (Index.Good.val ty))) (by simp)
      refine ⟨_,_,_,mid,?_,Visits.cons (p := .block rows[i]!.2) (d := d)
        early Index.Good.none order,post⟩
      have perm := seed (v := val) (mem i rfl) List.nodup_range bound
      rw [allPending bound,rowList] at perm
      exact perm.append_right [Part.expr last]
    | none =>
      obtain ⟨_,_,probe,rest⟩ := bindRun rest
      have next := mid.more probe
      split at rest
      · obtain ⟨val,_,early,rest⟩ := bindRun rest
        obtain ⟨_,valid,ty⟩ := (Index.step d).exprAt _ _ Index.Good.none
          (Index.Extent.refl _) next.valid early
        obtain ⟨_,order,post⟩ := done rest valid
          (Index.Good.some (Index.Good.siblingTy (Index.Good.val ty))) (by simp)
        change Visits _ (pending rows (empty rows) (List.range rows.size) ++ []) _ at order
        rw [allPending bound,rowList,List.append_nil] at order
        refine ⟨_,_,_,next,?_,Visits.cons (p := .expr last) (d := d) early Index.Good.none order,post⟩
        simp
      · cases w with
        | some t => simp at inferTest
        | none => exact plain next Index.Good.none rest
  · have le := (Index.Safe.needsContext _ (Index.Extent.refl _) reg.valid probe).1
    exact plain start (Index.Bound.more le good) rest

theorem schedule (reg : Operand.Region c b z root false) (good : Index.Good (Index.extent b) w)
    (run : (check d rows sites last w).run b = .ok (v,z)) : Scheduled c z root rows sites last := by
  obtain ⟨_,_,_,pre,order,visits,close⟩ := arrange (.nil reg.valid) good run
  exact ⟨_,_,_,pre.region reg,order,visits,close⟩

end Conditions


end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
