import Pipeline.Surface.Tr.Preservation.ScalarIRConverse

/-! # Experimental #249, checking finite path coverage for the unary model

The submitted lists are paths, newest state first. Their endpoints
represent states. A loop can close on any represented state, without
requiring ever longer paths. The check does no exploration.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (Model SafeC isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)
open Pipeline.Lowering (IRReach IRSafe checkLowering checkLowering_sound)
open ScalarDemo.Export (state)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {paths : List (List Val)}

namespace Scan

/-- Only endpoints count. Path admission is checked separately, including
for any empty or malformed lists that do not contribute an integer here. -/
def endpoints (paths : List (List Val)) : List SpockIR.Val :=
  paths.filterMap fun tr => match tr.head? with
    | some (.int n) => some (state n)
    | _ => none

/-- This family admits all candidates. Require that fact at each lookup.
An error, an empty expansion or an uncovered destination rejects the set. -/
def closed (c : SpockIR.Ctx) (xs : List SpockIR.Val) : Bool :=
  (c.initStates.toOption.any fun starts => !starts.isEmpty && starts.all fun x =>
    (c.stateIn x).toOption == some true && xs.any (fun a => decide (x = a))) &&
  xs.all fun x =>
    (c.predicate 1 x).toOption == some true &&
    (c.successors x).toOption.any fun ys => !ys.isEmpty && ys.all fun y =>
      (c.inModel x y).toOption == some true && xs.any (fun a => decide (y = a))

/-- Test the actual translated paths, source scans and the independent
IR invariant and expansion obligations on their finite endpoint set. -/
def checkCover (src : Source) (m : Model) (k : Int) (paths : List (List Val)) : Bool :=
  (paths.all fun tr => clean m tr && isTraceCB m tr &&
    (scan tr (fun p => sourceHit src p 0)).isNone) &&
  closed (Unary.run k) (endpoints paths)

private theorem permits (k : Int) (x y : SpockIR.Val) :
    (Unary.run k).inModel x y = .ok true := by
  rw [SpockIR.Ctx.inModel,Unary.permit]
  rfl

private theorem ok_iff {E A : Type} {x : Except E A} {a : A} :
    x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]

/-- The actual reset is a singleton. Every checked origin must have
a true predicate and a complete, nonempty, closed successor list. -/
theorem closed_iff (k : Int) (xs : List SpockIR.Val) :
    closed (Unary.run k) xs = true ↔ state 0 ∈ xs ∧
      ∀ x ∈ xs, (Unary.run k).predicate 1 x = .ok true ∧
        ∃ ys, (Unary.run k).successors x = .ok ys ∧ ys ≠ [] ∧ ∀ y ∈ ys, y ∈ xs := by
  simp [closed,Unary.start,Unary.permit,permits,Option.any_eq_true,ok_iff]

/-- Induction on constrained reachability, with no enumeration bound.
Checking a closed set suffices even if it contains extra states. -/
theorem closed_sound (v : Valid (requestAt f k) f.exterior.selection.key src) {xs}
    (pass : closed (Unary.run k) xs = true) :
    (∀ x, IRReach (Unary.run k) x → x ∈ xs) ∧ IRSafe (Unary.run k) := by
  obtain ⟨reset,each⟩ := (closed_iff k xs).mp pass
  have covered : ∀ x, IRReach (Unary.run k) x → x ∈ xs := by
    intro x h
    induction h with
    | init eq mem _ =>
      obtain rfl := Except.ok.inj (eq.symm.trans (Unary.start k))
      rwa [List.mem_singleton.mp mem]
    | step _ eq mem _ ih =>
      obtain ⟨_,_,done,_,all⟩ := each _ ih
      obtain rfl := Except.ok.inj (eq.symm.trans done)
      exact all _ mem
  refine ⟨covered,fun f hf => (List.not_mem_nil (a := f) hf).elim,?_,?_⟩
  · refine ⟨_,Unary.start k,⟨state 0,.head _,Unary.permit _ _⟩,
      fun x _ => ⟨⟨true,Unary.permit _ _⟩,?_⟩⟩
    rw [Unary.permit]
    intro bad
    cases bad
  · intro x r
    obtain ⟨n,rfl,_⟩ := ir_reflect v r
    obtain ⟨holds,ys,done,live,_⟩ := each _ (covered _ r)
    exact ⟨ys,done,(local_ir k n ys).mpr ⟨holds,live⟩⟩

private theorem represented (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t)
    (pathsOK : ∀ tr ∈ paths, clean t.model.M tr = true ∧ isTraceCB t.model.M tr = true)
    {x} (mem : x ∈ endpoints paths) : IRReach (Unary.run k) x := by
  obtain ⟨tr,visit,head⟩ := List.mem_filterMap.mp mem
  obtain ⟨hc,valid⟩ := pathsOK tr visit
  obtain ⟨u,a,_,_,_,_,lift⟩ := finite v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  split at head
  · rename_i n last
    obtain rfl := Option.some.inj head
    have h := (lift tr (· = row "n" n) (· = .int n) (fun _ => by simp [row])).mpr
      ⟨hc,valid,_,last,rfl⟩
    exact (finite_ir v _).mpr ⟨tr,
      (end_iff v _ _ (· = state n) (fun _ => by simp [row,state])).mp h⟩
  · contradiction

private theorem complete_set (v : Valid (requestAt f k) f.exterior.selection.key src) {xs}
    (exactSet : ∀ x, IRReach (Unary.run k) x ↔ x ∈ xs)
    (safe : IRSafe (Unary.run k)) : closed (Unary.run k) xs = true := by
  refine (closed_iff k xs).mpr ⟨(exactSet _).mp
    (.init (Unary.start k) (.head _) (Unary.permit _ _)),?_⟩
  intro x mem
  have r := (exactSet x).mpr mem
  obtain ⟨n,rfl,_⟩ := ir_reflect v r
  obtain ⟨ys,done,here⟩ := safe.local_ _ r
  obtain ⟨holds,live⟩ := (local_ir k n ys).mp here
  exact ⟨holds,ys,done,live,fun y hy =>
    (exactSet y).mp (.step r done hy (permits _ _ _))⟩

/-- For this request, validated paths remove any extra states. Characterize
success using independent path admission, exact endpoint coverage and IR
safety. A rejected sample alone gives no counterexample. -/
theorem cover_iff (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (paths : List (List Val)) :
    checkCover src t.model.M k paths = true ↔
      (∀ tr ∈ paths, SourceEnd src tr (fun _ => True)) ∧
      (∀ x, IRReach (Unary.run k) x ↔ x ∈ endpoints paths) ∧ IRSafe (Unary.run k) := by
  obtain ⟨u,a,_,_,ends,_⟩ := end_replay v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  simp only [checkCover,Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨tested,pass⟩
    obtain ⟨covered,safe⟩ := closed_sound v pass
    have good := fun tr mem => (tested tr mem).1
    exact ⟨fun tr mem => (ends.valid tr).mpr (good tr mem),
      fun x => ⟨covered x,represented v ok good⟩,safe⟩
  · rintro ⟨admitted,exactSet,safe⟩
    refine ⟨?_,complete_set v exactSet safe⟩
    intro tr mem
    refine ⟨(ends.valid tr).mp (admitted tr mem),?_⟩
    obtain ⟨w,b,_,_,scans⟩ := agreement v
    obtain rfl : t = w := Except.ok.inj (ok.symm.trans b)
    cases e : scan tr (fun p => sourceHit src p 0) with
    | none => rfl
    | some pre =>
      obtain ⟨_,_,hit⟩ := (typed_first v ok).mp ((scans tr).1.symm.trans e)
      obtain ⟨_,_,_,_,_,bad⟩ := from_replay v ok hit
      exact (bad safe).elim

/-- Two finite paths cover the cycle. The reset can also stutter, and
the duplicate returns at 1 need no separate copies of that endpoint. -/
theorem cycle (v : Valid (requestAt f 1) f.exterior.selection.key src)
    (ok : accept (requestAt f 1) f.exterior.selection.key = .ok t) :
    checkCover src t.model.M 1 [[.int 0],[.int 1,.int 0]] = true := by
  have start := Unary.start 1
  have allow := Unary.permit 1 (state 0)
  have init : IRReach (Unary.run 1) (state 0) := .init start (.head _) allow
  have next : (Unary.run 1).successors (state 0) = .ok [state 1,state 0,state 0] := Dump.enabled
  refine (cover_iff v ok _).mpr ⟨?_,?_,Dump.safe_ir⟩
  · intro tr mem
    apply (end_iff v tr _ (fun _ => True) (fun _ => Iff.rfl)).mpr
    refine ⟨⟨_,start,.head _,allow⟩,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨[],_,rfl,.refl _,trivial⟩
    · have edge : irLine (Unary.run 1) (state 0) (.int 1) (state 1) :=
        ⟨⟨_,next,.head _⟩,permits _ _ _,1,rfl,rfl⟩
      exact ⟨[.int 1],_,rfl,.step edge (.refl _),trivial⟩
  · intro x
    change IRReach (Unary.run 1) x ↔ x ∈ [state 0,state 1]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨fun h => Dump.cover h,?_⟩
    rintro (rfl | rfl)
    · exact init
    · exact .step init next (.head _) (permits _ _ _)

/-- A successful finite certificate discharges positive safety in the
actual accepted model and the source via the checked lowering. The last
equivalence concerns existence of a certificate, not a particular sample. -/
theorem positive (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering (Unary.run k) t.model.M = true ∧
      (∀ ps, checkCover src t.model.M k ps = true →
        SourceSafe src ∧ SafeC t.model.M ∧ IRSafe (Unary.run k) ∧
        ∀ tr ∈ ps, SourceEnd src tr (fun r => predicate src.layout src.invariant r = some true) ∧
          CheckedEnd t.model.M tr (fun s => ∃ p, t.model.M.invs[0]? = some p ∧
            t.model.M.ev (Model.env s) p = .ok (.bool true)) ∧
          IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok true)) ∧
      ((∃ ps, checkCover src t.model.M k ps = true) ↔ k = 1) := by
  obtain ⟨t,ok,label,pass,scans⟩ := agreement v
  obtain ⟨u,a,_⟩ := agreement_at v
  obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := a.accepted
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans accepted)
  refine ⟨t,ok,label,pass,?_,?_⟩
  · intro ps cert
    obtain ⟨admitted,_,ir⟩ := (cover_iff v ok ps).mp cert
    have typed := checkLowering_sound pass ir
    refine ⟨a.safety.mpr typed,typed,ir,?_⟩
    intro tr mem
    simp only [checkCover,Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none] at cert
    have miss := (scans tr).1.symm.trans (cert.1 tr mem).2
    exact ((none_on_path v ok (admitted tr mem)).mp miss).2.2.2
  · constructor
    · rintro ⟨ps,cert⟩
      obtain ⟨_,_,_,s,_,_⟩ := classified v
      exact s.mp (a.safety.mpr (checkLowering_sound pass ((cover_iff v ok ps).mp cert).2.2))
    · rintro rfl
      exact ⟨_,cycle v ok⟩

end Scan
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
