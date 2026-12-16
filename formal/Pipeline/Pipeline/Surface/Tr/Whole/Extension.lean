import Pipeline.Surface.Tr.Whole.Actions
import Pipeline.Surface.Tr.Collections.Set

/-! Experimental #248. Extend the tests independently at either predicate
position with membership in a filtered integer comprehension. -/

namespace Pipeline.Surface.Tr.Fragment.Whole
open _root_.Surface TypedTLA Preservation

def Members : Grammar := fun p b e =>
  let cx := context p b
  ∃ dom : Domains.Interval, ∃ q body filter sp outer,
    e = .mk (.binary .in_ q (.mk (.setOf body [dom.binder] filter) sp)) outer ∧
    Domains.Reads cx dom ∧ cx.tyAtRec cx.unit sp = some (.set .int) ∧
    cx.tyAtRec cx.unit q.sp = some .int ∧
    (Builder.scalar p.id "n" cx Γ [] .int 16 995 q).isSome = true ∧
    let child := cx.bind dom.name.text
    let env := Γ.extend (cx.name dom.name.text) .int
    (Builder.scalar p.id "n" child env [] .int 16 993 body).isSome = true ∧
    ∀ f, filter = some f → (Builder.scalar p.id "n" child env [] .bool 16 993 f).isSome = true

theorem membersSound : TestsSound Members := by
  intro g m p b e v h
  obtain ⟨dom,q,body,filter,sp,outer,rfl,reads,site,num,arg,value,test⟩ := h
  let cx := context p b
  let child := cx.bind dom.name.text
  let env := Γ.extend (cx.name dom.name.text) .int
  obtain ⟨u,query⟩ := ((Builder.scalar p.id "n" cx Γ [] .int 16 995 q).get arg).down
  obtain ⟨t,write⟩ := ((Builder.scalar p.id "n" child env [] .int 16 993 body).get value).down
  have condition : ∃ a, Collections.Filter p.id child "n" env 16 993 filter a := by
    cases filter with
    | none => exact ⟨_,.all⟩
    | some f =>
      obtain ⟨_,ok⟩ := ((Builder.scalar p.id "n" child env [] .bool 16 993 f).get (test f rfl)).down
      exact ⟨_,.test ok⟩
  obtain ⟨a,guard⟩ := condition
  have image := Collections.project (k := 990) (Δ := Γ) (Domains.derive (v.layout b) reads) guard write
  have setTy : cx.tyAt sp = .ok (.set .int) := by
    unfold Cx.tyAt Cx.checkTy cx
    rw [site]; rfl
  obtain ⟨term,hit,_⟩ := Collections.membership (outer := outer) (v.layout b) image setTy
    (q := q) (by rw [bvAt,num]; rfl) (by rw [bvAt,site]; rfl) query
  exact ⟨term,hit⟩

def Tests : Grammar := fun p b e => Scalar p b e ∨ Members p b e

theorem testsSound : TestsSound Tests := by
  intro g m p b e v h
  exact h.elim (scalarSound v) (membersSound v)

/-- No translator, target typing or preservation premise. Both entry predicates
can use either grammar. Choice coverage only claims translation. -/
theorem combined {g m p} (v : Valid g m p) (h : Covered Actions Tests p) :
    Translates g m p.src := complete actionsSound testsSound v h

end Pipeline.Surface.Tr.Fragment.Whole
