import Pipeline.Surface.Tr.Preservation.SequenceInput
import Pipeline.Surface.Tr.Preservation.ScalarTransport

/-! # Experimental #249, scalar replay at the Int64 boundary

The independent literal check guards the first edge. Expanding its
destination must still evaluate both increments of the shadowed let.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open Export (state context AtState Transport)
open SpockIR (i64max)
variable {q : Int} {src : Source} {t : TFull} {p : SpockIR.Program}

theorem fits {req : InputFile} (v : Valid (requestFor req q) req.key src) : i64 q = true := by
  have h := (step_size (ss := stmts q) (e := useX) v).2
  unfold stmts at h
  obtain ⟨f,sizes,final,one,loop,_⟩ := loop_input h
  simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
  obtain ⟨out,run,_⟩ := loop
  obtain ⟨_,t,hit,_⟩ := one (Witness.ident "x" 149) _ _ _ _ _ _ out run
  rw [expr] at hit
  change (do guard (i64 q); return ⟨.int,leaf⟩ : Option Typed) = some t at hit
  cases hq : i64 q
  · rw [hq] at hit
    contradiction
  · rfl

private theorem size_step (q : Int) (fit : i64 q = true) (s : Schema) (r : Requests) :
    functionSize s r true (stepHeader (stmts q) useX).2 =
      functionSize s r true (stepHeader (stmts 0) useX).2 := by
  have lit (env : Env) (want : Option SortTy) :
      expr s true 16 env false want (.mk (.int q) ⟨153,154⟩) =
      expr s true 16 env false want (.mk (.int 0) ⟨153,154⟩) := by
    rw [expr]
    change (do guard (i64 q); return ⟨.int,leaf⟩ : Option Typed) = _
    rw [fit]
    rfl
  simp only [functionSize,stepHeader,Witness.step,Witness.receiver,block,stmts,
    List.forIn_cons,List.forIn_nil,lit]
  rfl

/-- The value changes the selected declaration, but neither the syntax
check nor the inferred sizes once the literal fits. Compare only success. -/
private theorem same_size_check (q : Int) (fit : i64 q = true) :
    (bounded (request q) "demo").isSome = (bounded (request 0) "demo").isSome := by
  have wf : wellFormed (request q) = wellFormed (request 0) := by rfl
  have methods (a : Int) : (implementation (stmts a) useX).items =
      [(Capture.start "val").2,(stepHeader (stmts a) useX).2,Capture.allowed.2,Capture.safe.2] := rfl
  have eq (i : Int) : request i = graph (stmts i) useX := rfl
  unfold bounded
  rw [wf, eq, eq]
  simp only [original_graph]
  unfold Witness.withMethods read
  simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
    List.mapM_cons,List.mapM_nil,Option.bind_some,pure,methods,size_step q fit,
    Option.isSome_filter,Option.any_bind,Function.comp_def,Option.any_some]
  rfl

theorem valid_iff (q : Int) (req : InputFile := .demo) :
    (∃ src, Valid (requestFor req q) req.key src) ↔ i64 q = true := by
  constructor
  · rintro ⟨src,v⟩
    exact fits v
  · intro fit
    have ok : (bounded (request q) "demo").isSome = true :=
      (same_size_check q fit).trans (by decide +kernel)
    obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨src,reselect req (bounded_iff.mp hit)⟩

theorem room (fits : i64 q = true) :
    (i64 (q+1) = true ∧ i64 (q+1+1) = true) ↔ q ≤ i64max - 2 := by
  simp [i64,i64max] at *
  omega

/-- The upper two literals are valid at reset. The first failed sum
is MAX+1 in both cases, on different additions. -/
theorem excess (fits : i64 q = true) (short : ¬ q ≤ i64max - 2) :
    ((q = i64max ∧ i64 (q+1) = false) ∨
      (q = i64max-1 ∧ i64 (q+1) = true ∧ i64 (q+1+1) = false)) ∧
    outcome q q = i64max+1 := by
  have cases : q = i64max ∨ q = i64max-1 := by
    simp [i64,i64max] at *
    omega
  rcases cases with rfl | rfl <;> decide +kernel

def Failed (p : SpockIR.Program) (q : Int) (src : Source) (t : TFull) : Prop :=
  successors src (row "n" q) = ([],true) ∧ expansion (successors src (row "n" q)) = none ∧
  t.model.M.evA (targetEnv q) t.model.M.next = ([],true) ∧
  (ctx q).successors (.int q) = .error (Ordered.overflow (i64max+1)) ∧
  (context p).successors (state q) = .error (Ordered.overflow (i64max+1))

/-- One accepted model for all three readings and both IR representations. -/
structure Family (p : SpockIR.Program) (q : Int) (src : Source) (t : TFull) (req : InputFile := .demo) : Prop where
  link : Transport p q src t req
  first : AtState p q src t 0 true
  last : q ≤ i64max - 2 → AtState p q src t q (decide (q < 2))
  failed : ¬ q ≤ i64max - 2 → Failed p q src t

theorem family {req : InputFile} (v : Valid (requestFor req q) req.key src) :
    ∃ t, Family (Export.fixtureFor req.key q) q src t req := by
  obtain ⟨t,b⟩ := bridge v
  have h := Export.transport b
  have fit := fits v
  refine ⟨t,h,h.edge (n := 0) rfl rfl fit,fun ok => ?_,fun short => ?_⟩
  · obtain ⟨a,c⟩ := (room fit).mpr ok
    exact h.edge a c fit
  · obtain ⟨_,_,_,_,_,_,s,m,_,i⟩ := b.all q
    have e := (h.all q).2.2.2.1
    have bad := (excess fit short).2
    rw [bad] at s m i e
    exact ⟨s,by rw [s]; rfl,m,i,e⟩

theorem supported (q : Int) (req : InputFile := .demo) :
    (∃ src t, Family (Export.fixtureFor req.key q) q src t req) ↔ i64 q = true := by
  constructor
  · rintro ⟨_,_,h⟩
    exact fits h.link.scalar.valid
  · intro fit
    obtain ⟨src,v⟩ := (valid_iff q req).mpr fit
    exact ⟨src,family v⟩

/-- Recognition alone cannot put an out-of-range literal in the fragment. -/
theorem recognized_for (req : InputFile) {bytes : String} (pass : Export.checkFor req.key bytes = some q) :
    (∃ p src t, Export.decode bytes = .ok p ∧ Family p q src t req) ↔ i64 q = true := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact fits h.link.scalar.valid
  · intro fit
    obtain ⟨src,t,h⟩ := (supported q req).mpr fit
    exact ⟨_,src,t,Export.checked_for.mp pass,h⟩

theorem recognized {bytes : String} (pass : Export.check bytes = some q) :
    (∃ p src t, Export.decode bytes = .ok p ∧ Family p q src t) ↔ i64 q = true :=
  recognized_for .demo pass

namespace Family
variable {req : InputFile} (h : Family p q src t req)
include h

theorem complete :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max - 2) ∧
    (t.model.M.evA (targetEnv q) t.model.M.next = ([.int q],false) ↔ q ≤ i64max - 2) ∧
    ((context p).successors (state q) = .ok [state q] ↔ q ≤ i64max - 2) := by
  by_cases bound : q ≤ i64max - 2
  · obtain ⟨⟨_,_,_,_,a,b,_⟩,_,c,_⟩ := h.last bound
    simp [a,b,c,bound]
  · obtain ⟨_,a,b,_,c⟩ := h.failed bound
    simp [a,b,c,bound]

end Family
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
