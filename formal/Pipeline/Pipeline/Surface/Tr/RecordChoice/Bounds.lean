import Pipeline.Surface.Tr.RecordChoice.Terms
import Pipeline.Surface.Tr.RangeState.Range

/-! Extend the single-column range interface to the two-column case.
Equal bounds may share a boundExprs entry, even at distinct field sites. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls
open RangeState (Bounds)

abbrev Γ := Pipeline.Model.selfTy S
abbrev Closed : TyEnv := fun _ => none

def column (b : Bounds) : Column := ⟨b.field,toString b.lo,toString b.hi⟩
def pairOf (id : Nat) (a b : Bounds) : Pair := ⟨id,a.owner,column a,column b⟩

def current : T Γ S := ⟨.var "self",.var rfl⟩
def ranges (a b : Bounds) : T Γ .bool :=
  Tm.and (Tm.mem (Tm.fst current) a.domain) (Tm.mem (Tm.snd current) b.domain)

def boundCx (st : Check.St) : Cx := { st, unit := 0, fn := "type_ok" }

structure Literal (st : Check.St) (n : Int) (sp : Span) : Prop where
  found : st.boundExprs.get? (toString n) = some (RangeState.lit n sp,0,false)
  plain : Plain (boundCx st) sp
  scalar : bvAt (boundCx st) sp = none

structure Ranges (st : Check.St) (id : Nat) (a b : Bounds) : Prop where
  layout : Layout (pairOf id a b) st
  firstLo : Literal st a.lo a.lower
  firstHi : Literal st a.hi a.upper
  lastLo : Literal st b.lo b.lower
  lastHi : Literal st b.hi b.upper

variable {st : Check.St} {id : Nat} {a b : Bounds}

theorem Literal.read {n : Int} {sp : Span} (h : Literal st n sp) :
    trBound 1000 .empty Γ (boundCx st) (toString n) = .ok (Tm.intLit n,false) := by
  have term := integerAt (translate (Form.int (cx := boundCx st) (Δ := Γ) (k := 997)
    n h.plain h.scalar))
  rw [trBound]
  simp only [boundCx,h.found]
  change (do let t ← trAt 999 .empty Γ (boundCx st) .int (RangeState.lit n sp)
             pure (t,false)) = _
  erw [term]
  rfl

private def check (st : Check.St) (b : Bounds) (j : Nat) : Open .empty .bool :=
  fun env => do
    let (l,_) ← trBound 1000 .empty env (boundCx st) (toString b.lo)
    let (r,excl) ← trBound 1000 .empty env (boundCx st) (toString b.hi)
    let (l,r) := if excl then exclBounds l r else (l,r)
    return Tm.mem (← (← fieldS [.int,.int] j (fun _ => Tm.var "self") env).at .int "an integer")
      (Tm.rangeSet l r)

theorem Ranges.generated (h : Ranges st id a b) :
    typeOkOf st (.def_ id) S 0 = .ok (some (ranges a b)) := by
  have outer : tyOk (Φ := .empty) (boundCx st) 0 400 (.def_ id) (fun _ => Tm.var "self") =
      .ok (some (andsO [check st a 0,check st b 1])) := by
    rw [tyOk]
    have slot := h.layout.slot
    have unit := h.layout.unit
    simp only [pairOf] at slot unit
    simp only [boundCx,h.layout.clear,slot,unit]
    rfl
  change (do
    match ← tyOk (Φ := .empty) (boundCx st) 0 400 (.def_ id) (fun _ => Tm.var "self") with
    | some f => return some (← f Γ)
    | none => return none) = _
  rw [outer]
  simp only [Bind.bind,Except.bind,andsO,check,h.firstLo.read,h.firstHi.read,
    h.lastLo.read,h.lastHi.read]
  rfl

end Pipeline.Surface.Tr.RecordChoice
