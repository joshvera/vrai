import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSource
import Pipeline.Surface.Tr.Whole.Records.BodyStmtReady

/-! F0019, #440. Transfer pattern support across the committed
schedule. Impl registrations refer back to source files, and specs
remain available either in the file or in the installed table. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots

variable {s t : St} {c : Cx} {sp : Span}

theorem transfer (src : Tables (site c sp) s)
    (eq : Log.indexes true t = Log.indexes true s) (located : Pass.Located t) :
    Tables (site c sp) t := by
  simp only [Log.indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at eq
  obtain ⟨⟨units,consts,names,structs,types,_,model,specs,_⟩,_⟩ := eq
  have files : Files (site c sp) t.units := by rw [units]; exact src.files
  constructor
  · rw [names]; exact src.names
  · rw [consts]; exact src.consts
  · rw [structs]; exact src.structs
  · rw [types]; exact src.types
  · rintro key xs hit ⟨u,i⟩ mem
    exact (files u).1 (.impl i) (located.1 key xs hit u i mem).2
  · rintro ⟨u,i⟩ mem
    exact (files u).1 (.impl i) (located.2.1 u i mem).2
  · rw [model]; exact src.model
  · rintro k ⟨spec,u⟩ hit
    have a : Log.available s u spec := by rw [← specs]; exact .inr ⟨k,hit⟩
    rcases a with orig | ⟨j,read⟩
    · exact (src.files u).1 (.spec spec) orig
    · exact src.specs j _ read
  · intro _ v _; cases v <;> exact True.intro
  · exact files

theorem backedOfReady (h : Sites.Ready c.st s) : Backed c s :=
  fun _ src => transfer src h.tables h.sources

theorem finalTables {g m} {w : History g m c.st} (p : Phases w)
    (src : Tables (site c sp) p.declared) : Tables (site c sp) c.st :=
  transfer src ((Log.sequence p).history w.completed).tables (Sites.Ready.final p).sources

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {d n : Nat}
  {tail e : SExpr} {act : Bool} {xs : List SStmt} {Γ : TypedTLA.TyEnv}

/-- The selected job supplies actual source impls. All statements
preceding the initializer preserve that property. -/
theorem pathLocated {g m} (history : History g m st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail act d b xs n Γ c) : Pass.Located b := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,visit,_,_,_,enter,_⟩ := RhsSlots.selectedEntry history selected entry
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
    have ready := (Sites.Ready.visit (w := history) (List.mem_of_getElem? pos)).block hit
    exact (Pass.Safe.enter.progress (b := true) enter).located ready.sources
  | @suffix d a u stmt _ _ _ _ _ _ _ _ head _ ih =>
    have safe : Pass.Safe (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt) := by
      have _ih := Pass.step d
      split
      · exact _ih.stepStmtAt stmt
      · cases stmt <;> unfold BodyStmt.binding <;> checker_effect
    exact (safe.progress (b := true) head).located ih

/-- The annotation and any negative action probe run before the RHS.
The subsequent successful visit supplies the same locked indexes. -/
theorem backedAtRhs {p ann loc w}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) b
      (.let_ p ann e loc :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) act d b ann e w z) : Backed (scanCx c) z := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨_,_,expr,post⟩ := here.rhsCaches selected start
  have read := ((Log.step d).exprAt _ _).run expr
  exact backedOfReady ⟨(post.retained.before read).tables.symm,
    start.progress.located (pathLocated history selected here.path)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
