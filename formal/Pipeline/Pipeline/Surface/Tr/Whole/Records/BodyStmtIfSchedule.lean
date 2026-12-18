import Pipeline.Surface.Tr.Whole.Records.BodyStmtConditional

/-! F0019, #440. Recover the exact inference seed, condition and block
inputs of a flattened value conditional. The condition loop skips a
previously checked block, but still runs that row's condition. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLayout.Conditions
open BodyHistory (bindRun)

variable {b u z : St} {Γ : TyEnv} {c : Cx} {d i : Nat} {v : V}
  {w : Option Check.Ty} {last : SExpr} {rows : Array Row} {sites : Array Span}
  {a out : Acc} {prior : Option V} {is : List Nat}

private theorem search {found}
    (run : (is.findM? (infer rows)).run b = .ok (found,u)) :
    u = b ∧ ∀ j, found = some j → j ∈ is := by
  induction is with
  | nil => cases run; exact ⟨rfl,by intro j eq; contradiction⟩
  | cons i is ih =>
    rw [List.findM?] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,read,done⟩ := bindRun head
    cases done
    cases Binary.contextUnchanged read
    split at rest
    · cases rest
      exact ⟨rfl,by intro j eq; cases eq; exact List.mem_cons_self⟩
    obtain ⟨same,hit⟩ := ih rest
    exact ⟨same,fun j h => List.mem_cons_of_mem _ (hit j h)⟩

def blank (rows : Array Row) := rows.map fun _ => (none : Option V)

def Seek (b : St) (rows : Array Row) (w : Option Check.Ty) (idx : Option Nat) : Prop :=
  w.isNone = true ∧
  (Check.needsContext (tail rows[0]!.2)).run b = .ok (true,b) ∧
  ((List.range rows.size).findM? (infer rows)).run b = .ok (idx,b)

inductive Start (d : Nat) (b : St) (rows : Array Row) (last : SExpr) (w : Option Check.Ty) :
    St → Acc → Option V → Prop where
  | direct {flag} (read : (Check.needsContext (tail rows[0]!.2)).run b = .ok (flag,b))
      (skip : (w.isNone && flag) ≠ true) :
      Start d b rows last w b (w,none,blank rows) none
  | contextual (seek : Seek b rows w none)
      (read : (Check.needsContext last).run b = .ok (true,b)) :
      Start d b rows last w b (w,none,blank rows) none
  | block {i v u : _} (seek : Seek b rows w (some i)) (lt : i < rows.size)
      (run : (Check.blockAt d rows[i]!.2 none).run b = .ok (v,u)) :
      Start d b rows last w u
        (some (Check.siblingTy v.ty),some v.ty,(blank rows).set! i (some v)) none
  | final {v u : _} (seek : Seek b rows w none)
      (read : (Check.needsContext last).run b = .ok (false,b))
      (run : (Check.exprAt d last none).run b = .ok (v,u)) :
      Start d b rows last w u (some (Check.siblingTy v.ty),some v.ty,blank rows) (some v)

theorem start (run : (check d rows sites last w).run b = .ok (v,z)) :
    ∃ u a prior, Start d b rows last w u a prior ∧
      (BodyLayout.Conditions.complete d rows sites last a prior).run u = .ok (v,z) := by
  unfold check at run
  obtain ⟨flag,_,probe,rest⟩ := bindRun run
  cases Binary.contextUnchanged probe
  split at rest
  · rename_i yes
    obtain ⟨empty,rfl⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨found,_,seek,rest⟩ := bindRun rest
    obtain ⟨rfl,mem⟩ := search seek
    have selected : Seek _ rows w found := ⟨empty,probe,seek⟩
    cases found with
    | some i =>
      obtain ⟨_,_,early,more⟩ := bindRun rest
      exact ⟨_,_,_,.block selected (List.mem_range.mp (mem i rfl)) early,more⟩
    | none =>
      obtain ⟨flag,_,read,more⟩ := bindRun rest
      cases Binary.contextUnchanged read
      cases flag with
      | false =>
        obtain ⟨_,_,early,rest⟩ := bindRun more
        exact ⟨_,_,_,.final selected read early,rest⟩
      | true => exact ⟨_,_,_,.contextual selected read,more⟩
  · exact ⟨_,_,_,.direct probe (by assumption),rest⟩

def save (a : Acc) (i : Nat) (v : V) : Acc :=
  let vs := a.2.2.set! i (some v)
  if a.1.isNone then (some (Check.siblingTy v.ty),some v.ty,vs)
  else (a.1,a.2.1,vs)

inductive Advance (d : Nat) (rows : Array Row) (i : Nat) (a : Acc) (m : St) :
    Acc → St → Prop where
  | block {v z : _} (empty : a.2.2[i]!.isNone = true)
      (run : (Check.blockAt d rows[i]!.2 a.1).run m = .ok (v,z)) :
      Advance d rows i a m (save a i v) z
  | skip (present : a.2.2[i]!.isNone ≠ true) : Advance d rows i a m a m

inductive Prefix (d : Nat) (b : St) (rows : Array Row) (last : SExpr) (w : Option Check.Ty)
    (prior : Option V) : List Nat → Acc → St → Prop where
  | first {u a : _} (init : Start d b rows last w u a prior) :
      Prefix d b rows last w prior (List.range rows.size) a u
  | next {i is a u x m a' z : _}
      (before : Prefix d b rows last w prior (i::is) a u)
      (test : (Check.exprAt d rows[i]!.1 (some .bool)).run u = .ok (x,m))
      (step : Advance d rows i a m a' z) : Prefix d b rows last w prior is a' z

theorem Prefix.frame (pre : Prefix d b rows last w prior is a u)
    (base : BodyExpr.Frame c.st b Γ c) : BodyExpr.Frame c.st u Γ c := by
  induction pre with
  | first init =>
    cases init with
    | direct | contextual => exact base
    | block _ _ run => exact base.transport (BodyExpr.blockPreserves run)
    | final _ _ run => exact base.transport (BodyExpr.exprPreserves run)
  | next _ test step ih =>
    have mid := ih.transport (BodyExpr.exprPreserves test)
    cases step with
    | skip => exact mid
    | block _ run => exact mid.transport (BodyExpr.blockPreserves run)

theorem loopCons (run : (loop d rows (i::is) a).run b = .ok (out,z)) :
    ∃ x m a' u, (Check.exprAt d rows[i]!.1 (some .bool)).run b = .ok (x,m) ∧
      Advance d rows i a m a' u ∧ (loop d rows is a').run u = .ok (out,z) := by
  unfold loop at run
  rw [List.forIn_cons] at run
  obtain ⟨_,_,row,rest⟩ := bindRun run
  obtain ⟨x,m,test,arm⟩ := bindRun row
  split at arm
  · rename_i absent
    obtain ⟨y,u,body,done⟩ := bindRun arm
    refine ⟨_,_,_,_,test,.block absent body,?_⟩
    split at done <;> cases done <;> simp only [save, *,↓reduceIte] <;> exact rest
  · cases arm
    exact ⟨_,_,_,_,test,.skip (by assumption),rest⟩

theorem Prefix.finish (pre : Prefix d b rows last w prior is a u)
    (run : (loop d rows is a).run u = .ok (out,z)) : Prefix d b rows last w prior [] out z := by
  induction is generalizing a u with
  | nil => cases run; exact pre
  | cons i is ih =>
    obtain ⟨_,_,_,_,test,step,rest⟩ := loopCons run
    exact ih (.next pre test step) rest

/-- Later rows are untouched by the loop. Only the initial inference
probe can populate a slot whose test is still to come. -/
theorem Prefix.pending (pre : Prefix d b rows last w prior is a u) :
    is.Nodup ∧ a.2.2.size = rows.size ∧ ∀ j ∈ is, j < rows.size ∧
      (a.2.2[j]!.isNone ≠ true → Seek b rows w (some j) ∧
        ∃ y m, (Check.blockAt d rows[j]!.2 none).run b = .ok (y,m) ∧ a.2.2[j]! = some y) := by
  induction pre with
  | first init =>
    refine ⟨List.nodup_range,by cases init <;> simp [blank],?_⟩
    intro j mem
    have lt := List.mem_range.mp mem
    refine ⟨lt,?_⟩
    have empty : (blank rows)[j]! = none := by
      rw [getElem!_pos _ _ (by simpa [blank] using lt)]
      simp [blank]
    cases init with
    | direct | contextual | final => simp [empty]
    | @block i y m seek _ run =>
      by_cases eq : i = j
      · subst i
        exact fun _ => ⟨seek,y,_,run,by simp [lt,blank]⟩
      · have miss : ((blank rows).set! i (some y))[j]! = none := by simp [blank,lt,eq]
        exact fun bad => (bad (by rw [miss]; rfl)).elim
  | @next i is a u x m a' z _ test step ih =>
    obtain ⟨nd,size,each⟩ := ih
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    refine ⟨nd,?_,?_⟩
    · cases step with
      | skip => exact size
      | block => unfold save; split <;> simp [size]
    intro j mem
    obtain ⟨lt,prior⟩ := each j (List.mem_cons_of_mem i mem)
    have same : a'.2.2[j]! = a.2.2[j]! := by
      cases step with
      | skip => rfl
      | block =>
        have ne : i ≠ j := fun eq => miss (eq.symm ▸ mem)
        have bound : j < a.2.2.size := size.symm ▸ lt
        unfold save
        split <;> simp [bound,ne]
    rw [same]
    exact ⟨lt,prior⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional