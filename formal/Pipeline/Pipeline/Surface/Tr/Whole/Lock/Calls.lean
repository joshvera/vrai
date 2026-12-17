import Pipeline.Surface.Tr.Whole.Lock.Helper

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

/-! The helper receives the current self and binds its parameter to the
chosen local. Each call gets its own resolution and argument site. -/

variable {st : Check.St} {Δ : TyEnv} {k : Nat} {w : Var}

def checkCx (st : Check.St) (ls : List (String × Var)) : Cx :=
  { (invRef.caller st) with locals := ls }
def callee (st : Check.St) : Cx :=
  { st,unit := 0,key := "State::lock_cs",fn := "State::lock_cs",
    stack := ["State::lock_cs","State::lock_inv"],self := some "self" }

def heldBy (s : Δ "self" = some State) (p : Δ w = some .int) :=
  let body := holder (Δ := Δ.extend "State::lock_cs.p" .int)
    ⟨.var "self",.var s⟩ ⟨.var "State::lock_cs.p",.var rfl⟩
  Tm.letIn "State::lock_cs.p" (key p) body

variable {ls : List (String × Var)} {x : Nat} {v : String}

structure Argument (ls : List (String × Var)) (x : Nat) (v w : String) : Prop where
  site : types.lookup (x,x+4) = some (.def_ 1)
  method : resolutions.lookup (x+5,x+12) = some (some (.fn "State::lock_cs"))
  arg : resolutions.lookup (x+13,x+13+1) = some (some (.local_ v))
  width : v.utf8ByteSize = 1
  name : ls.lookup v = some w

theorem Sites.bindHelper (h : Sites st) (a : Argument ls x v w) (s : Δ "self" = some State)
    (p : Δ w = some .int) :
    bindParams (k+11) .empty Δ (checkCx st ls) (callee st) [param 1014] [Proc] [.int]
      [.mk none (Lock.localVar v (x+13))] helper.body = .ok ⟨.bool,heldBy s p⟩ := by
  let c := checkCx st ls
  have sc : Scope c Δ := ⟨h,rfl,rfl,s⟩
  let env := Δ.extend "State::lock_cs.p" .int
  have sub : Scope ((callee st).bind "p") env := ⟨h,rfl,rfl,s⟩
  have arg : trDest (k+10) .empty Δ c Proc .int (Lock.localVar v (x+13)) = .ok (key p) := by
    rw [trDest,sc.sites.plain.want]
    change trAt (k+9) .empty Δ c .int (Lock.localVar v (x+13)) = _
    rw [trAt.eq_def]
    change (do let t ← tr (k+8) .empty Δ c (Lock.localVar v (x+13)); t.at .int "an expression") = _
    rw [sc.sites.localVar sc.unit a.arg a.width (w := w) a.name p]; rfl
  rw [bindParams.eq_def]; dsimp only [param]
  erw [arg]
  change (do
    let b ← bindParams (k+10) .empty env c ((callee st).bind "p") [] [] [] [] helper.body
    return (⟨b.ty,Tm.letIn "State::lock_cs.p" (key p) b.tm⟩ : STm .empty Δ)) = _
  rw [bindParams.eq_def]
  change (do
    let b ← trBlock (k+9) .empty env ((callee st).bind "p") [] inCs
    return (⟨b.ty,Tm.letIn "State::lock_cs.p" (key p) b.tm⟩ : STm .empty Δ)) = _
  rw [trBlock.eq_def]; dsimp only
  erw [sub.helper (k := k) rfl rfl]; rfl

theorem Sites.inlineHelper (h : Sites st) (a : Argument ls x v w) (s : Δ "self" = some State)
    (p : Δ w = some .int) (fresh : (checkCx st ls).freshScope "State::lock_cs" = "State::lock_cs") :
    inlineFn (k+12) .empty Δ (checkCx st ls) "State::lock_cs" (some ⟨State,⟨.var "self",.var s⟩⟩)
      (some (recv x)) [.mk none (Lock.localVar v (x+13))] = .ok ⟨.bool,heldBy s p⟩ := by
  let c := checkCx st ls
  have sc : Scope c Δ := ⟨h,rfl,rfl,s⟩
  have lay : c.lay (.def_ 1) = .ok State := by rw [Cx.lay,sc.sites.lay]; rfl
  have fresh' : c.freshScope "State::lock_cs" = "State::lock_cs" := fresh
  change inlineFn (k+12) .empty Δ c _ _ _ _ = _
  rw [inlineFn]
  simp only [sc.sites.helperDef,helper,Witness.receiver,sc.sites.helperSig,List.mapM_cons,
    List.mapM_nil,lay,show c.lay Proc = .ok .int from rfl,show c.lay .bool = .ok .bool from rfl,
    sc.unit,show c.recs = [] from rfl,show c.active = ["State::lock_inv"] from rfl,fresh',
    Bind.bind,Except.bind,pure,Except.pure]
  erw [h.bindHelper (k := k) a s p]
  erw [h.plain.want (c := {c with key := "State::lock_cs"}) inCs.sp]
  rfl

theorem Sites.call (h : Sites st) (a : Argument ls x v w) (s : Δ "self" = some State)
    (p : Δ w = some .int) (fresh : (checkCx st ls).freshScope "State::lock_cs" = "State::lock_cs") :
    tr (k+14) .empty Δ (checkCx st ls) (Lock.call v x) = .ok ⟨.bool,heldBy s p⟩ := by
  let c := checkCx st ls
  have sc : Scope c Δ := ⟨h,rfl,rfl,s⟩
  have ty : c.checkTy (recv x).sp = .ok (.def_ 1) := by
    rw [Cx.checkTy,sc.unit]; erw [sc.sites.read a.site]; rfl
  have read : readsHandler c (.def_ 1) = .ok () := by rw [readsHandler,sc.sites.plain.clear]; rfl
  change tr (k+14) .empty Δ c _ = _
  rw [Lock.call,tr,sc.sites.plain.want]
  rw [trMethod] <;> try solve | simp [recv]
  simp only [ty,read,sc.receiver (k := k+11),Bind.bind,Except.bind]
  erw [sc.sites.lookup a.method]
  change (do
    return ← inlineFn (k+12) .empty Δ c "State::lock_cs" (some ⟨State,sc.base⟩)
      (some (recv x)) [.mk none (Lock.localVar v (x+13))]) = _
  erw [h.inlineHelper (k := k) a s p fresh]

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
