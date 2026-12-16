import Pipeline.Surface.Tr.Handshake.Terms

/-! Retain both memberships, their two set literals and the name inv. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (bin lit asInt asBool block)
open Std.Do

variable {st : Check.St} {cx : Cx} {s : MemberSite} {k : Nat}

theorem setBody (h : Layout cx.st) (u : cx.unit = 0) (r : MemberReads cx.st s) :
    tr (k+5) .empty Env cx s.bits = .ok ⟨.set .int,bitsT⟩ := by
  have ty : cx.tyAt s.set = .ok (.set .int) := by
    rw [Cx.tyAt,Cx.checkTy,h.read u r.set]; rfl
  have zero := asInt (literal (k := k+1) (env := Env) 0 h u r.zero)
  have one := asInt (literal (k := k) (env := Env) 1 h u r.one)
  unfold MemberSite.bits
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx),ty,Bind.bind,Except.bind,trListAt,zero,one]
  rfl

theorem membership (i : Port) (h : Layout cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") (r : MemberReads cx.st s) :
    tr (k+7) .empty Env cx (s.test i) = .ok ⟨.bool,Tm.mem i.value bitsT⟩ := by
  have l : bvAt cx (readPort i s.value).sp = none := noBits h u r.value.ty
  have b : bvAt cx s.set = none := by rw [bvAt,h.read u r.set]; rfl
  have val := asInt (projected (k := k+1) i h u self r.value)
  have set := setBody (k := k) h u r
  unfold MemberSite.test bin
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx)]
  rw [trBinary.eq_def]
  unfold MemberSite.bits at set ⊢
  have right : bvAt cx (_root_.Surface.Expr.mk (.set [lit 0 s.zero,lit 1 s.one]) s.set).sp =
      none := b
  simp only [l,right,set,Bind.bind,Except.bind,val]
  rfl

private theorem spec {α : Type} {p : E α} {y : α} (hit : p = .ok y)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 y) Q := by
  rw [hit]
  exact fun h => h

private theorem success {α : Type} {p : E α} {y : α}
    (wp : ⦃⌜True⌝⦄ p ⦃⇓ z => ⌜z = y⌝⦄) : p = .ok y := by
  cases p with
  | ok t => exact congrArg Except.ok (show t = y from wp trivial)
  | error _ => exact False.elim (wp trivial)

private theorem conjunction {l r : SExpr} {v w : Term Env .bool} (sp : Span)
    (h : Layout cx.st) (lt : bvAt cx l.sp = none) (rt : bvAt cx r.sp = none)
    (hl : trAt k .empty Env cx .bool l = .ok v) (hr : trAt k .empty Env cx .bool r = .ok w) :
    tr (k+2) .empty Env cx (bin .and l r sp) = .ok ⟨.bool,Tm.and v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx)]
  rw [trBinary.eq_def]
  simp only [lt,rt]
  have left := spec hl
  have right := spec hr
  apply success
  mvcgen [left,right] <;> rfl

theorem invBlock (h : Reads cx.st) (u : cx.unit = 0) (self : cx.self = some "self") :
    trBlockAt 1000 .empty Env cx .bool [] invBody = .ok invT := by
  have plain {s : MemberSite} (r : MemberReads cx.st s) : bvAt cx s.outer = none := by
    rw [bvAt,h.toLayout.read u r.outer]; rfl
  have l := membership (k := 988) .p h.toLayout u self h.left
  have r := membership (k := 988) .c h.toLayout u self h.right
  exact block (conjunction (l := leftSite.test .p) (r := rightSite.test .c)
    ⟨1013,1049⟩ h.toLayout (plain h.left) (plain h.right) (asBool l) (asBool r))

theorem invLookup (h : Reads st) : refFn st invRef = .ok (invFn,0,"State::inv") := by
  simp only [refFn,invRef,ref,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,h.invRes,h.inv]

private theorem predicateBlock {f : SFn} {key : String} {e : SExpr}
    {inner : Cx} {sp recv : Span} (shape : f.body = .mk [] e sp)
    (self : f.selfParam = some ⟨.move,recv⟩) (args : f.params = [])
    (bindState : Cx.checkedState
      { st, unit := 0, key, fn := f.name.text, stack := [f.name.text] } f = .ok inner) :
    statePredFn st S EmptyEnv (f,0,key) = trBlockAt 1000 .empty Env inner .bool [] e := by
  unfold statePredFn
  generalize (1000 : Nat) = fuel
  simp only [shape,self,args,bindState,Bind.bind,Except.bind]
  rfl

theorem invariant (h : Reads st) : statePred st S invRef = .ok invT := by
  let cx : Cx := { st, unit := 0, fn := "inv", key := "State::inv", stack := ["inv"] }
  let inner := { cx with self := some "self" }
  have recv : cx.checkedState invFn = .ok inner := by
    simp only [Cx.checkedState,cx,h.effects]; rfl
  rw [statePred,statePredIn,invLookup h]
  change statePredFn st S EmptyEnv (invFn,0,"State::inv") = _
  have shape : invFn.body = .mk [] invBody ⟨1003,1055⟩ := rfl
  have self : invFn.selfParam = some ⟨.move,⟨989,993⟩⟩ := rfl
  exact (predicateBlock (key := "State::inv") (st := st) shape self rfl recv).trans
    (invBlock (cx := inner) h rfl rfl)

end Pipeline.Surface.Tr.Handshake
