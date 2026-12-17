import Pipeline.Surface.Tr.Whole.Lock.Boolean

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)


variable {cx : Cx} {Δ : TyEnv} {k : Nat} {st : Check.St}

theorem boolBlock {e : SExpr} {b : Tm .empty Δ .bool}
    (a : tr k .empty Δ cx e = .ok ⟨.bool,b⟩) :
    trBlockAt (k+2) .empty Δ cx .bool [] e = .ok b := by
  rw [trBlockAt.eq_def]
  change (do let t ← trBlock (k+1) .empty Δ cx [] e; t.at .bool "a block") = _
  rw [trBlock.eq_def]; dsimp only; erw [a]; rfl

theorem boolEnd {e : SExpr} {b : Tm .empty Δ .bool}
    (a : tr k .empty Δ cx e = .ok ⟨.bool,b⟩) (all : Bool) :
    trQuant (k+3) .empty Δ cx all [] [] e = .ok b := by
  rw [trQuant.eq_def]
  exact boolBlock a

def exclusiveTerm : Tm .empty Env .bool :=
  Tm.forallIn "lock_inv.i" domain (Tm.forallIn "lock_inv.j" domain mutexTerm)
def occupiedTerm : Tm .empty Env .bool := Tm.existsIn "lock_inv.p" domain singleHeld
def takenTerm := Tm.eq (Tm.snd here) (Tm.intLit 0)
def invTerm := Tm.and exclusiveTerm (Tm.imp occupiedTerm takenTerm)

theorem Sites.exclusive (h : Sites st) :
    tr (k+28) .empty Env (checkCx st []) Lock.exclusive = .ok ⟨.bool,exclusiveTerm⟩ := by
  let c := checkCx st []
  let inner := checkCx st [("i","lock_inv.i")]
  have body := boolEnd (h.mutex (k:=k)) true
  have j : trQuant (k+26) .empty One inner true [binder "j" 1189] [] Lock.mutex =
      .ok (Tm.forallIn "lock_inv.j" domain mutexTerm) := by
    rw [trQuant.eq_def]; dsimp only [binder]
    erw [Sites.binderDom (cx:=inner) (x:=1189) (Δ:=One) (k:=k+19) h (by decide) rfl]
    change (do return Tm.forallIn "lock_inv.j" domain (← trQuant (k+25) .empty Two (checkCx st pairLocals) true [] [] Lock.mutex)) = _
    rw [body]; rfl
  have q : trQuant (k+27) .empty Env c true
      [binder "i" 1180,binder "j" 1189] [] Lock.mutex = .ok exclusiveTerm := by
    rw [trQuant.eq_def]; dsimp only [binder]
    erw [Sites.binderDom (cx:=c) (x:=1180) (Δ:=Env) (k:=k+20) h (by decide) rfl]
    change (do return Tm.forallIn "lock_inv.i" domain (← trQuant (k+26) .empty One inner true [binder "j" 1189] [] Lock.mutex)) = _
    erw [j]; rfl
  rw [Lock.exclusive,tr,h.plain.want (c:=c)]
  erw [q]; rfl

theorem Sites.occupied (h : Sites st) :
    tr (k+19) .empty Env (checkCx st []) Lock.occupied = .ok ⟨.bool,occupiedTerm⟩ := by
  let c := checkCx st []
  have body := boolEnd (h.call (Δ:=Single) (k:=k)
    (show Argument singleLocal 1283 "p" "lock_inv.p" from ⟨rfl,rfl,rfl,rfl,rfl⟩) rfl rfl rfl) false
  have q : trQuant (k+18) .empty Env c false
      [binder "p" 1273] [] (Lock.call "p" 1283) = .ok occupiedTerm := by
    rw [trQuant.eq_def]; dsimp only [binder]
    erw [Sites.binderDom (cx:=c) (x:=1273) (Δ:=Env) (k:=k+11) h (by decide) rfl]
    change (do return Tm.existsIn "lock_inv.p" domain (← trQuant (k+17) .empty Single (checkCx st singleLocal) false [] [] (Lock.call "p" 1283))) = _
    erw [body]; rfl
  rw [Lock.occupied,tr,h.plain.want (c:=c)]
  erw [q]; rfl

theorem Sites.predicate (h : Sites st) :
    trBlockAt (k+33) .empty Env (invRef.caller st) .bool [] assertion = .ok invTerm := by
  have sc : Scope (checkCx st []) Env := ⟨h,rfl,rfl,rfl⟩
  have link : tr (k+28) .empty Env (checkCx st []) linked =
      .ok ⟨.bool,Tm.imp occupiedTerm takenTerm⟩ :=
    sc.logic false ⟨1265,1320⟩ rfl rfl (h.occupied (k:=k+6))
      (sc.test (x:=1305) (y:=1318) (k:=k+20) 0 ⟨1305,1319⟩ rfl rfl rfl)
  exact boolBlock (sc.logic true ⟨1176,1320⟩ rfl rfl (h.exclusive (k:=k)) link)

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
