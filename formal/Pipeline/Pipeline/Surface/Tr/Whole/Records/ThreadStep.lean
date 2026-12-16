import Pipeline.Surface.Tr.Whole.Records.ThreadTerms

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
open _root_.Surface TypedTLA
open Witness (ident path)
variable {st : Check.St} {k : Nat}

theorem Sites.self (h : Sites st) (sp : Span) :
    trAt (k+2) .empty Body (inside st) State (.mk .selfValue sp) = .ok selfVar := by
  rw [trAt.eq_def]
  simp only [tr,h.plain.want (c := inside st)]
  rfl

theorem Sites.pc (h : Sites st) (x : Nat)
    (hit : (inside st).tyAtRec 0 ⟨x,x+4⟩ = some (.def_ 1)) :
    tr (k+3) .empty Body (inside st) (readPc x) = .ok ⟨MapTy,Tm.fst selfVar⟩ := by
  have ty : (inside st).checkTy ⟨x,x+4⟩ = .ok (.def_ 1) := by rw [Cx.checkTy]; erw [hit]; rfl
  have fs : (inside st).structFields (.def_ 1) = .ok fields := by rw [Cx.structFields]; erw [h.slot]; rfl
  have read : readsHandler (inside st) (.def_ 1) = .ok () := by rw [readsHandler]; erw [h.plain.clear]; rfl
  rw [readPc,tr,h.plain.want (c := inside st)]
  simp only [_root_.Surface.Expr.sp,ty,read,fs,Tables.row (cx := inside st) h.toTables,Bind.bind,Except.bind]
  erw [h.self (k := k)]
  rfl

theorem Sites.keyTerm (h : Sites st) (x : Nat)
    (hit : (inside st).resAtRec 0 ⟨x,x+1⟩ = some (.local_ "t")) :
    trAt (k+3) .empty Body (inside st) .int (localT x) = .ok keyVar := by
  have r : (inside st).res ⟨x,x+1⟩ = .ok (.local_ "t") := by rw [Cx.res]; erw [hit]; rfl
  rw [trAt.eq_def]
  simp only [localT,path,ident,tr,h.plain.want (c := inside st),trPath]
  erw [r]; rfl

theorem Sites.test (h : Sites st) :
    trAt (k+10) .empty Body (inside st) .bool guardExpr = .ok allowed := by
  have left : bvAt (inside st) ⟨530,540⟩ = none := by
    rw [bvAt]; erw [h.idx]; change (match Front.lay st Front.layDepth (.def_ 0) with
      | some (.bv s w) => some (s,w) | _ => none) = none
    rw [Front.layDepth,h.toTables.tag 996]
  have right : bvAt (inside st) ⟨544,549⟩ = none := by
    rw [bvAt]; erw [h.phase]; change (match Front.lay st Front.layDepth (.def_ 0) with
      | some (.bv s w) => some (s,w) | _ => none) = none
    rw [Front.layDepth,h.toTables.tag 996]
  have tag := Tables.ctor (cx := inside st) (Δ := Body) (k := k+4) h.toTables h.tag rfl (.inl rfl)
  have b : trAt (k+7) .empty Body (inside st) Pc (start 544) = .ok initialPc := by
    rw [trAt.eq_def]; simp only [start,tr,h.plain.want (c := inside st)]
    erw [tag]; rfl
  have a : tr (k+7) .empty Body (inside st) (.mk (.index (readPc 530) (localT 538)) ⟨530,540⟩) =
      .ok ⟨Pc,Tm.mapIdx (Tm.fst selfVar) keyVar⟩ := by
    rw [tr,h.plain.want (c := inside st)]
    simp only [h.pc (k := k+3) 530 h.base,h.keyTerm (k := k+3) 538 h.key,Bind.bind,Except.bind]
    rfl
  rw [trAt.eq_def]
  change (do let v ← tr (k+9) .empty Body (inside st) guardExpr; v.at .bool "an expression") = _
  rw [guardExpr,tr,h.plain.want (c := inside st)]
  simp only [trBinary,_root_.Surface.Expr.sp,left]
  erw [right]
  erw [a]
  simp only [Bind.bind,Except.bind,b]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
