import Pipeline.Surface.Tr.Whole.Records.ThreadStep

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
open _root_.Surface TypedTLA
open Witness (ident path)
variable {st : Check.St} {k : Nat}

theorem Sites.changeMap (h : Sites st) :
    trDest (k+7) .empty Body (inside st) MapField MapTy update = .ok updated := by
  have ty : (inside st).checkTy ⟨582,589⟩ = .ok MapField := by
    rw [Cx.checkTy]; erw [h.recv]; rfl
  have tag := Tables.ctor (cx := inside st) (Δ := Body) (k := k)
    h.toTables h.finish rfl (.inr rfl)
  have arg : trAt (k+3) .empty Body (inside st) Pc done = .ok finalPc := by
    rw [trAt.eq_def]; simp only [done,tr,h.plain.want (c := inside st)]
    erw [tag]; rfl
  have call : tr (k+5) .empty Body (inside st) update = .ok ⟨MapTy,updated⟩ := by
    rw [update,tr,h.plain.want (c := inside st)]
    rw [trMethod] <;> try solve | simp [readPc]
    have checked : (inside st).checkTy (readPc 582).sp = .ok MapField := ty
    simp only [checked,h.pc (k := k) 582 h.base',Bind.bind,Except.bind]
    erw [h.builtin]
    change (do
      let key ← trAt (k+3) .empty Body (inside st) .int (localT 597)
      let value ← trAt (k+3) .empty Body (inside st) Pc done
      return (⟨MapTy,Tm.mapUpdate (Tm.fst selfVar) key value⟩ : STm .empty Body)) = _
    erw [h.keyTerm (k := k) 597 h.key',arg]; rfl
  rw [trDest]
  erw [h.plain.want (c := inside st) update.sp]
  change trAt (k+6) .empty Body (inside st) MapTy update = _
  rw [trAt.eq_def]
  change (do let v ← tr (k+5) .empty Body (inside st) update; v.at MapTy "an expression") = _
  rw [call]; rfl

def count : SExpr := .mk (.field (.mk .selfValue ⟨616,620⟩) (ident "counter" 621)) ⟨616,628⟩

theorem Sites.increase (h : Sites st) :
    trDest (k+8) .empty Body (inside st) .int .int plusOne = .ok added := by
  have ty : (inside st).checkTy ⟨616,620⟩ = .ok (.def_ 1) := by
    rw [Cx.checkTy]; erw [h.base'']; rfl
  have fs : (inside st).structFields (.def_ 1) = .ok fields := by
    rw [Cx.structFields]; erw [h.slot]; rfl
  have read : readsHandler (inside st) (.def_ 1) = .ok () := by
    rw [readsHandler]; erw [h.plain.clear]; rfl
  have lhs : trAt (k+4) .empty Body (inside st) .int count = .ok (Tm.snd selfVar) := by
    rw [trAt.eq_def]
    change (do let v ← tr (k+3) .empty Body (inside st) count; v.at .int "an expression") = _
    rw [count,tr,h.plain.want (c := inside st)]
    simp only [_root_.Surface.Expr.sp,ty,read,fs,Tables.row (cx := inside st) h.toTables,
      Bind.bind,Except.bind]
    erw [h.self (k := k)]; rfl
  have l : bvAt (inside st) ⟨616,628⟩ = none := by rw [bvAt]; erw [h.counter]; rfl
  have r : bvAt (inside st) ⟨631,632⟩ = none := by rw [bvAt]; erw [h.one]; rfl
  have rhs : trAt (k+4) .empty Body (inside st) .int (.mk (.int 1) ⟨631,632⟩) =
      .ok (Tm.intLit 1) := by
    simp only [trAt,tr,h.plain.want (c := inside st),r]; rfl
  have op : tr (k+6) .empty Body (inside st) plusOne = .ok ⟨.int,added⟩ := by
    rw [plusOne,tr,h.plain.want (c := inside st)]
    simp only [trBinary,_root_.Surface.Expr.sp,l,r]
    erw [lhs,rhs]; rfl
  rw [trDest]
  erw [h.plain.want (c := inside st) plusOne.sp]
  change trAt (k+7) .empty Body (inside st) .int plusOne = _
  rw [trAt.eq_def]
  change (do let v ← tr (k+6) .empty Body (inside st) plusOne; v.at .int "an expression") = _
  rw [op]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
