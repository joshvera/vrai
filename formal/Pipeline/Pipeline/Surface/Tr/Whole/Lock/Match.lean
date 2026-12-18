import Pipeline.Surface.Tr.Whole.Lock.Updates

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

variable {st : Check.St} {k : Nat}

def pcTerm : Tm .empty Step Pc :=
  Tm.mapIdx (Tm.fst (⟨.var "self",.var rfl⟩ : Tm .empty Step State))
    ⟨.var "State::step.p",.var rfl⟩

def active (i : Nat) : Tm .empty Branch .bool :=
  let m := Pipeline.Surface.Tr.generated "m"
  let ignored := Pipeline.Surface.Tr.generated "ignore"
  Tm.matchSum (⟨.var scrutinee,.var rfl⟩ : Tm .empty Branch Pc)
    ignored (Tm.boolLit (decide (0 = i))) m
    (Tm.matchSum (a := .bool) (b := .sum .bool .bool) ⟨.var m,.var rfl⟩
      ignored (Tm.boolLit (decide (1 = i))) m
      (Tm.matchSum (a := .bool) (b := .bool) ⟨.var m,.var rfl⟩
        ignored (Tm.boolLit (decide (2 = i))) m
        (Tm.letIn (a := .bool) ignored ⟨.var m,.var rfl⟩ (Tm.boolLit (decide (3 = i))))))

def takeLock := Ta.req unlocked (Ta.ret (value 2 (some 0)))
def branches : List (Ta .empty Branch State) :=
  [Ta.req (active 0) (Ta.ret (value 1 none)),Ta.req (active 1) takeLock,
   Ta.req (active 2) (Ta.ret (value 3 none)),Ta.req (active 3) (Ta.ret (value 0 (some 1)))]
def stepAct := Ta.letAct scrutinee pcTerm (Ta.any branches)

theorem Sites.acquire (h : Sites st) :
    trA (k+13) .empty Branch (own st) _ (Alg.act .empty State) (Out.top State)
      (Lock.acquire free) = .ok takeLock := by
  have test : trAt (k+11) .empty Branch (own st) .bool free = .ok unlocked := by
    rw [trAt.eq_def]
    change (do let a ← tr (k+10) .empty Branch (own st) free; a.at .bool "an expression") = _
    erw [h.branch.test (k := k+5) (x := 668) (y := 681) 1 ⟨668,682⟩ rfl rfl rfl]; rfl
  have body := h.write (k := k) (show Write 700 728 2 "Cs" (some 0) from
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,.inr rfl⟩)
  rw [trA.eq_def]
  change trBlockA (k+12) .empty Branch (own st) _ (Alg.act .empty State) (Out.top State)
    [.require free ⟨660,683⟩] (changeState 700 728 "Cs" (some 0)) = _
  rw [trBlockA.eq_def]
  change (do
    return Ta.req (← trAt (k+11) .empty Branch (own st) .bool free)
      (← trBlockA (k+11) .empty Branch (own st) _ (Alg.act .empty State) (Out.top State) []
      (changeState 700 728 "Cs" (some 0)))) = _
  rw [test,trBlockA.eq_def]
  dsimp only
  erw [body]; rfl

private theorem flat {α} {a : α} {m : E α} {retry : String → E α} (hit : m = .ok a) :
    tryTranslation m pure retry = .ok a := by rw [hit]; rfl

theorem Sites.matchStep (h : Sites st) :
    trMatchA (k+14) .empty Step (own st) _ (Alg.act .empty State) (Out.top State)
      (indexed 549) (arms free) = .ok stepAct := by
  have c : Scope (own st) Step := ⟨h,rfl,rfl,rfl⟩
  have typ : (own st).checkTy (indexed 549).sp = .ok (.def_ 0) := by
    rw [Cx.checkTy,c.unit]; erw [c.sites.read (i := 549) (j := 559) (t := .def_ 0) rfl]; rfl
  have scrut : tr (k+13) .empty Step (own st) (indexed 549) = .ok ⟨Pc,pcTerm⟩ :=
    c.index (k := k+9) (w := "State::step.p") rfl rfl rfl rfl
  have a := h.write (k := k+3) (show Write 580 599 1 "L1" none from
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,.inl rfl⟩)
  have b := h.acquire (k := k)
  have d := h.write (k := k+3) (show Write 784 803 3 "L2" none from
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,.inl rfl⟩)
  have e := h.write (k := k+3) (show Write 846 874 0 "L0" (some 1) from
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,.inr rfl⟩)
  rw [trMatchA.eq_def]
  simp only [typ,scrut,Bind.bind,Except.bind]
  apply flat
  have info : (own st).ctorInfo (.def_ 0) = .ok [("L0",[]),("L1",[]),("Cs",[]),("L2",[])] := by
    rw [Cx.ctorInfo,c.sites.tags]; rfl
  have pts : (own st).payloadTys (.def_ 0) = .ok [.bool,.bool,.bool,.bool] := by
    simp only [Cx.payloadTys,Cx.ctors,c.sites.tags]; rfl
  have l0 : ctorArm "L0" [] (k+13) (arms free) = .ok ([],changeState 580 599 "L1" none) := rfl
  have l1 : ctorArm "L1" [] (k+13) (arms free) = .ok ([],Lock.acquire free) := rfl
  have cs : ctorArm "Cs" [] (k+13) (arms free) = .ok ([],changeState 784 803 "L2" none) := rfl
  have l2 : ctorArm "L2" [] (k+13) (arms free) = .ok ([],changeState 846 874 "L0" (some 1)) := rfl
  have known : flatNames (own st) (.def_ 0) (arms free) = true := by
    simp only [flatNames,arms,arm,List.all_cons,flatPattern,Cx.flatCtor,Cx.lookupCtor,info] <;> rfl
  simp only [info,known,Bool.not_true,Bool.false_eq_true,pts,
    List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,List.map_nil,
    l0,l1,cs,l2,List.isEmpty_nil,↓reduceIte,Bind.bind,Except.bind,pure,Except.pure]
  erw [a,b,d,e]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
