import Pipeline.Surface.Tr.Whole.Records.ThreadActions

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
open _root_.Surface TypedTLA
open Witness (ident path ty)
variable {st : Check.St} {cx : Cx} {Δ : TyEnv} {k : Nat}

theorem Tables.ctor (h : Tables cx.st) {sp i}
    (hit : cx.resAtRec 0 sp = some (.ctor (.def_ 0) i)) (unit : cx.unit = 0)
    (which : i = 0 ∨ i = 1) :
    trPath (k+1) .empty Δ cx sp =
      .ok ⟨Pc,if i = 0 then initialPc else finalPc⟩ := by
  rw [trPath,Cx.res,unit,hit]
  simp only [pure,Except.pure,Bind.bind,Except.bind,Cx.payloadTys,Cx.ctors,h.tags]
  rcases which with rfl | rfl <;> rfl

theorem Sites.initMap (h : Sites st) :
    trDest (k+9) .empty Closed (initCx st) MapField MapTy initialMap = .ok chart := by
  let c := initCx st
  have dom := Tables.binder (cx := c) (x := 420) (t := 423) (k := k) (Δ := Closed)
    h.toTables h.initPat rfl
  have tag := Tables.ctor (cx := c.bind "t") (k := (k+3)) (Δ := Closed.extend "init.t" .int)
    h.toTables h.initTag rfl (.inl rfl)
  have tyMap : c.tyAt ⟨403,431⟩ = .ok MapTy := by
    rw [Cx.tyAt,Cx.checkTy]; erw [h.mapSite]
    exact Tables.mapType (cx := c) h.toTables
  rw [trDest]
  erw [h.plain.want (c := c) initialMap.sp]
  change trAt (k+8) .empty Closed c MapTy initialMap = _
  rw [trAt.eq_def]
  change (do let t ← tr (k+7) .empty Closed c initialMap; t.at MapTy "an expression") = _
  have child : tr (k+5) .empty (Closed.extend "init.t" .int) (c.bind "t") (start 410) =
      .ok ⟨Pc,initialPc⟩ := by
    rw [start,tr,h.plain.want (c := c.bind "t")]
    exact tag
  have value : trAt (k+6) .empty (Closed.extend "init.t" .int) (c.bind "t") Pc (start 410) =
      .ok initialPc := by
    rw [trAt.eq_def]
    change (do let t ← tr (k+5) .empty (Closed.extend "init.t" .int) (c.bind "t") (start 410)
               t.at Pc "an expression") = _
    rw [child]; rfl
  have term : tr (k+7) .empty Closed c initialMap = .ok ⟨MapTy,chart⟩ := by
    rw [initialMap,tr,h.plain.want (c := c)]
    simp only [tyMap,thread,localT,path,ident,Bind.bind,Except.bind]
    erw [dom]
    erw [value]
    rfl
  rw [term]; rfl

theorem Sites.initBlock (h : Sites st) :
    trBlockA (k+13) .empty Closed (initCx st) _ (Alg.act .empty State) (Out.top State) []
      (.mk (.struct (path "State" 391) [] initWrites none) ⟨391,445⟩) = .ok initAct := by
  let cx := initCx st
  have zero : trDest (k+9) .empty Closed cx .int .int (.mk (.int 0) ⟨442,443⟩) = .ok (Tm.intLit 0) := by
    have bv : bvAt cx ⟨442,443⟩ = none := by rw [bvAt]; erw [h.num]; rfl
    simp only [trDest,h.plain.want (c := cx),trAt,tr,bv]; rfl
  have layout := Tables.record (cx := cx) h.toTables h.recordInit rfl
  have hit := Families.Records.construct (gs := initWrites) layout
    (.cons (.explicit (x := ident "pc" 399) rfl (h.initMap (k := k)))
      (.cons (.explicit (x := ident "counter" 433) rfl zero) .nil)) (path "State" 391) []
  rw [trBlockA.eq_def]
  change trA (k+12) .empty Closed cx _ (Alg.act .empty State) (Out.top State) _ = _
  rw [trA.eq_def]
  dsimp only
  erw [hit]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
