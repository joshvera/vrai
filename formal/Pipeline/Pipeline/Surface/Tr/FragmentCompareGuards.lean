import Pipeline.Surface.Tr.FragmentGuardStep
import Pipeline.Surface.Tr.FragmentMixedTr

/-! # Experimental F0019 / #248, guard sequences with typed comparison trees -/

namespace Pipeline.Surface.Tr.Fragment.CompareGuards
open _root_.Surface Syntax Sequential Mixed

/-- Source syntax only. A receiver needs no local path resolutions. -/
def Conditions (ss : List SStmt) : Prop :=
  ∀ stmt ∈ ss, ∃ c p ps qs n, stmt = .require c p ∧ GroupedFormula c ps qs [] n

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

/-- Bound a guard by three calls per expression level and one trAt.
One trBlockA per statement shares its remainder with the suffix. -/
def budget (ss : List SStmt) := ss.length + (3 * 16 + 1)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {ps : TypeWrites}
  {g : Graph} {m : String} {src : Source}

theorem previous (old : Guarded.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,n,cost⟩
  · exact .inl prior
  unfold Fuel.step at cost
  split at cost <;> try contradiction
  rename_i rest q outer shape
  refine .inr ⟨act,rest,q,outer,shape,?_⟩
  suffices ∀ xs k, Fuel.guards 3 xs = some k → Conditions xs from this _ _ cost
  intro xs
  induction xs with
  | nil => simp [Conditions]
  | cons stmt xs ih =>
    intro k c
    cases stmt <;> try contradiction
    rw [Fuel.guards] at c
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at c
    obtain ⟨_,first,b,tail,_⟩ := c
    obtain ⟨_,tree,_⟩ := Fuel.nest first
    refine List.forall_mem_cons.mpr ⟨?_,ih b tail⟩
    suffices ∀ {e spans}, BoolNest e spans → ∃ ps qs n, GroupedFormula e ps qs [] n by
      obtain ⟨_,_,_,t⟩ := this tree
      exact ⟨_,_,_,_,_,rfl,t⟩
    intro e spans t
    induction t with
    | lit => exact ⟨_,_,_,.lit _ _⟩
    | neg _ _ ih => obtain ⟨_,_,_,u⟩ := ih; exact ⟨_,_,_,.neg _ u⟩
    | group _ _ _ ih => obtain ⟨_,_,_,u⟩ := ih; exact ⟨_,_,_,.group _ _ u⟩

/-- Parameter of the existing pure expression induction. No graph,
checker state, actual guard or translation context is replaced. -/
def view (h : Header) : Header := (h.1,guardSignature h.2.name)

theorem key (h : Header) : headerKey (view h) = headerKey h := by
  obtain ⟨_|o,f⟩ := h <;> rfl

theorem context (has : h.2.selfParam.isSome = true) (st : _root_.Surface.Check.St) :
    NamedLt.bound (view h) st = NamedLt.bound h st := by
  obtain ⟨u,eq⟩ := Option.isSome_iff_exists.mp has
  simp only [NamedLt.bound,NamedLt.context,key,Cx.bindState,eq]
  rfl

/-- Mark lists follow Mixed.save's reverse execution order. The
terminal self write is included. Each subtree carries its own bound. -/
inductive Plan (s : Schema) (h : Header) (sp : Span) : List SStmt → TypeWrites → Prop where
  | done : Plan s h sp [] [(sp,.state)]
  | guard {c p xs flat n tail ys}
      (tree : GroupedFormula c xs flat [] n) (small : n ≤ 16)
      (input : Input s (view h) c) (rest : Plan s h sp tail ys) :
      Plan s h sp (.require c p :: tail) (ys ++ xs)

/-- Induct on the independent scan, charging each guard for its own
source nodes. The terminal self read establishes the receiver even
before an initializer supplies the scalar layout. -/
theorem scan {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (allows result : List SStmt → Prop) (cost : List SStmt → Nat)
    (forms : allows ss) (zero : cost [] = 0) (done : result [])
    (head : ∀ {stmt tail}, allows (stmt :: tail) →
      ∃ c q, stmt = .require c q ∧ allows tail)
    (step : ∀ {c q tail v}, allows (.require c q :: tail) →
      Signature s (view h) → infer s (view h) 16 false (some .bool) c = some v →
      result tail → cost (.require c q :: tail) ≤ 1 + v.size.nodes + cost tail ∧
        result (.require c q :: tail)) :
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧ result ss := by
  obtain ⟨t,run,_⟩ := input
  have cap := size t run
  rw [shape] at run
  have scan : scanAt 16 s h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
      (some (resultSort h.2)) [] ss (.mk .selfValue sp) = some t := run
  suffices h.2.selfParam.isSome = true ∧ cost ss + (([] : List Size).map (·.nodes)).sum ≤
      t.size.nodes ∧ result ss by
    obtain ⟨has,len,proof⟩ := this
    exact ⟨has,by omega,proof⟩
  refine scan_induction (fun ρ sizes tail => ρ = Sequential.locals h [] → allows tail →
    h.2.selfParam.isSome = true ∧ cost tail + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧
    result tail) scan ?_ ?_ rfl forms
  · rintro _ zs v last eq rfl _
    refine ⟨?_,by simp [zero,eq,node]; omega,done⟩
    rw [expr] at last
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at last
    obtain ⟨_,hit,rfl⟩ := last
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [Sequential.locals,formalNames,absent,empty] at hit
    · rename_i present empty
      simp [present]
    · rename_i x ty pos absent one
      have ne := placed.param_name (x := x) (t := ty) (sp := pos) (by simp [one])
      simp [Sequential.locals,formalNames,absent,one,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)] at hit
    · contradiction
  · rintro _ zs stmt tail _ cond rfl cases
    obtain ⟨c,q,rfl,more⟩ := head cases
    obtain ⟨_,v,val,_,ih⟩ := cond c q rfl
    obtain ⟨has,len,rest⟩ := ih rfl more
    simp [node] at len
    have method : h.1.isSome = true := by
      have params := sig.2.2
      unfold Params at params
      split at params <;> first | assumption | contradiction | rename_i absent _; simp [absent] at has
    have vc : infer s (view h) 16 false (some .bool) c = some v := by
      simpa only [infer,view,Sequential.locals,List.map_nil,List.nil_append,formalNames,has,
        guardSignature,Option.isSome_some,↓reduceIte] using val
    suffices Signature s (view h) by
      obtain ⟨bound,out⟩ := step cases this vc rest
      exact ⟨has,by omega,out⟩
    refine ⟨?_,?_,method⟩
    · obtain ⟨_,present⟩ := Option.isSome_iff_exists.mp method
      simpa only [view,present] using sig.1
    · unfold Schema.resolve
      have name : typeName (view h).2.ret = some "Bool" := by
        simp [view,guardSignature,typeName,one,show short "Bool" = true by decide,guard]
      rw [name]
      rfl

theorem derive {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (forms : Conditions ss) :
    h.2.selfParam.isSome = true ∧ budget ss ≤ 305 ∧ ∃ ps, Plan s h sp ss ps := by
  suffices h.2.selfParam.isSome = true ∧ ss.length ≤ 256 ∧ ∃ ps, Plan s h sp ss ps by
    exact ⟨this.1,by unfold budget; have := this.2.1; omega,this.2.2⟩
  refine scan placed sig input size shape Conditions (fun xs => ∃ ps, Plan s h sp xs ps)
    List.length forms rfl ⟨_,.done⟩ ?_ ?_
  · intro _ _ ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,_,_,_,_,rfl,_⟩ := first
    exact ⟨_,_,rfl,rest⟩
  · rintro c q tail v ok signature val ⟨_,rest⟩
    obtain ⟨_,_,_,_,_,eq,tree⟩ := (List.forall_mem_cons.mp ok).1
    cases eq
    refine ⟨by simp; omega,_,.guard tree ?_ ⟨placed.guardSignature,signature,rfl,
      16,false,some .bool,v,val⟩ rest⟩
    exact (group_bound (s := s) (h := view h) tree val).1

end Pipeline.Surface.Tr.Fragment.CompareGuards
