import Pipeline.Surface.Tr.Whole.Records.Bodies
import Pipeline.Surface.Tr.FragmentWitness

/-! The checked layout of increment_abstract. A map from a range to two
nullary constructors contributes one universal check over the map domain. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
open _root_.Surface TypedTLA
open Preservation.Extension (Pred)

abbrev Pc := Ty.sum .bool .bool
abbrev MapTy := Ty.map .int Pc
abbrev State := Ty.pair MapTy .int
abbrev Env := Model.selfTy State
abbrev Thread := Check.Ty.range "1" "2"
abbrev MapField := Check.Ty.map Thread (.def_ 0)
def fields : List Check.Field := [⟨"pc",MapField⟩,⟨"counter",.int⟩]

def domain {Δ} : Tm .empty Δ (.set .int) := Tm.rangeSet (Tm.intLit 1) (Tm.intLit 2)
def here : Tm .empty Env State := ⟨.var "self",.var rfl⟩
private abbrev typeKey := Pipeline.Surface.Tr.generated "type" "398"

def generated : Pred State :=
  Tm.forallIn typeKey (Tm.mapDom (Tm.fst here))
    (Tm.mem ⟨.var typeKey,.var rfl⟩ domain)

structure Tables (st : Check.St) : Prop where
  plain : NamedLt.Plain st
  mono : st.monoTy = {}
  tags : st.types[0]? = some ⟨"Pc",.variant [⟨"Start",[]⟩,⟨"Done",[]⟩]⟩
  slot : st.types[1]? = some ⟨"State",.struct fields⟩
  unit : st.typeUnits[1]? = some 0
  state : st.stateTy = some (.def_ 1)
  lo : st.boundExprs.get? "1" = some (.mk (.int 1) ⟨246,247⟩,0,false)
  hi : st.boundExprs.get? "2" = some (.mk (.int 2) ⟨250,251⟩,0,false)
  lower : st.tyAt.get? (0,246,247) = some .int
  upper : st.tyAt.get? (0,250,251) = some .int

variable {st : Check.St} {cx : Cx}

theorem Tables.tag (h : Tables st) (k : Nat) :
    Front.lay st (k+4) (.def_ 0) = some Pc := by
  rw [Front.lay]; simp only [h.plain.clear,h.tags]; rfl

theorem Tables.lay (h : Tables st) :
    Front.lay st Front.layDepth (.def_ 1) = some State := by
  rw [Front.layDepth,Front.lay]
  simp only [h.plain.clear,h.slot]
  change (do return Front.tupTy (← Front.layAll st 999 [MapField,.int])) = _
  rw [Front.layAll,Front.lay,h.tag 993]; rfl

theorem Tables.mapType (h : Tables cx.st) : cx.lay MapField = .ok MapTy := by
  rw [Cx.lay,Front.layDepth,Front.lay,h.tag 995]; rfl

theorem Tables.row (h : Tables cx.st) : fields.mapM (cx.lay ·.ty) = .ok [MapTy,.int] := by
  rw [fields,List.mapM_cons,h.mapType]; rfl

theorem Tables.bound (h : Tables cx.st) {Δ : TyEnv} {k : Nat} {x : String} {n : Int} {sp : Span}
    (site : cx.st.boundExprs.get? x = some (.mk (.int n) sp,0,false))
    (ty : cx.st.tyAt.get? (0,sp.lo,sp.hi) = some .int) :
    trBound (k+3) .empty Δ cx x = .ok (Tm.intLit n,false) := by
  rw [trBound]
  simp only [site,trAt,tr,bvAt,Cx.tyAtRec,h.mono,h.plain.wants,h.plain.mono,Cx.wantAtRec]
  have hit : cx.st.tyAt[(0,sp.lo,sp.hi)]? = some .int := ty
  simp [hit]; rfl

theorem Tables.range (h : Tables st) :
    typeOkOf st (.def_ 1) State 0 = .ok (some generated) := by
  let c : Cx := {st,unit := 0,fn := "type_ok"}
  have payload : c.payloadTys (.def_ 0) = .ok [.bool,.bool] := by
    simp only [Cx.payloadTys,Cx.ctors,c,h.tags]; rfl
  have pc (v : SOpen .empty) : tyOk c 0 398 (.def_ 0) v = .ok none := by
    rw [tyOk]
    simp only [show c.st.opaqueTys = [] from h.plain.clear,
      show c.st.types[0]? = _ from h.tags,payload]; rfl
  have m : c.lay (.def_ 0) = .ok Pc := by
    rw [Cx.lay,Front.layDepth]; erw [h.tag 996]; rfl
  have lower (Δ : TyEnv) : trBound 1000 .empty Δ c "1" = .ok (Tm.intLit 1,false) :=
    Tables.bound (cx := c) (k := 997) h h.lo h.lower
  have upper (Δ : TyEnv) : trBound 1000 .empty Δ c "2" = .ok (Tm.intLit 2,false) :=
    Tables.bound (cx := c) (k := 997) h h.hi h.upper
  let key : Open .empty .bool := fun Δ => do
    let (l,_) ← trBound 1000 .empty Δ c "1"
    let (r,excl) ← trBound 1000 .empty Δ c "2"
    let (l,r) := if excl then exclBounds l r else (l,r)
    return Tm.mem (← varAt typeKey .int) (Tm.rangeSet l r)
  have chart (v : SOpen .empty) :
      tyOk c 0 399 MapField v = .ok (some (fun Δ => do
        let map ← (do (← v Δ).at MapTy "a map")
        return Tm.forallIn typeKey (Tm.mapDom map) (← key (Δ.extend typeKey .int)))) := by
    rw [tyOk]
    simp only [pc,m]
    rfl
  change (do match ← tyOk c 0 400 (.def_ 1) (fun _ => Tm.var (Φ := .empty) "self") with
          | some p => return some (← p _)
          | none => return none) = _
  have slot : c.st.types[1]? = some ⟨"State",.struct fields⟩ := h.slot
  rw [tyOk]
  simp only [slot,show c.st.opaqueTys = [] from h.plain.clear,show c.st.typeUnits[1]? = some 0 from h.unit,
    fields,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,List.zipIdx_cons,List.zipIdx_nil,
    Tables.mapType (cx := c) h,chart]
  have bound : key (Env.extend typeKey .int) =
      .ok (Tm.mem ⟨.var typeKey,.var rfl⟩ domain) := by
    unfold key
    rw [lower,upper]; rfl
  change (do
    let a ← (do return Tm.forallIn typeKey (Tm.mapDom (Tm.fst here)) (← key (Env.extend typeKey .int)))
    return some a) = _
  rw [bound]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
