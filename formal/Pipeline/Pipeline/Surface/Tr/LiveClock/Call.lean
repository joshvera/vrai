import Pipeline.Surface.Tr.LiveClock.Reads

/-! The binary closure calls a pure method with one state argument.
The receiver is already a variable. The result binds the actual 'next'
once to a fresh formal before reading it in the helper body. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock

abbrev HelperEnv := Δ.extend "State::hc_nxt.next" .int

def helperTerm : T HelperEnv .bool :=
  Tm.eq ⟨.var "State::hc_nxt.next",.var rfl⟩ (update rfl)
def called : T Δ .bool := Tm.letIn "State::hc_nxt.next" future helperTerm
def changes : T Δ .bool := Tm.not (Tm.eq future present)
def edgeTerm : T Δ .bool := Tm.and called changes

def stepCx (st : Check.St) :=
  ((context st bounds alwaysTick).bindVar "s" "self").bindVar "next" "next"

def helperCx (st : Check.St) : Cx :=
  { st, unit := 0, key := "State::hc_nxt", fn := "State::hc_nxt",
    stack := ["State::hc_nxt",RangeState.key bounds alwaysTick], self := some "self" }

variable {st : Check.St}

theorem helperHit (h : Reads st) :
    tr 988 .empty HelperEnv ((helperCx st).bind "next") helperBody =
      .ok ⟨.bool,helperTerm⟩ := by
  let cx := (helperCx st).bind "next"
  have l := localField (cx := cx) (env := HelperEnv) (v := "State::hc_nxt.next")
    (k := 982) h rfl h.formal rfl rfl
  have r := updateTerm (cx := cx) (env := HelperEnv) (k := 976) h.layout rfl rfl rfl h.rhs
  exact compareInt false ⟨719,773⟩ (cx := cx) h.layout (l := lhs.after bounds "next")
    (r := helperRhs.body bounds) (noBits h.layout rfl h.formal.ty (.inl rfl))
    (noBits h.layout rfl h.rhs.ite (.inr rfl)) l (asInt r)

theorem argument (h : Reads st) :
    trDest 990 .empty Δ (stepCx st) (.def_ 0) .int arg = .ok future := by
  have a := localTerm (cx := stepCx st) (env := Δ) (v := "next") (x := "next")
    (k := 986) h rfl ⟨1133,1137⟩ h.actual rfl rfl
  rw [trDest.eq_def]
  simp only [h.layout.wantAt (stepCx st) rfl]
  change (do let t ← trAt 989 .empty Δ (stepCx st) .int arg; pure t) = _
  rw [show trAt 989 .empty Δ (stepCx st) .int arg = .ok future from asInt a]

theorem boundHelper (h : Reads st) :
    bindParams 991 .empty Δ (stepCx st) (helperCx st) helper.params [.def_ 0] [.int]
      [.mk none arg] helper.body = .ok ⟨.bool,called⟩ := by
  rw [bindParams.eq_def]
  simp only [helper,argument h,Bind.bind,Except.bind,ident]
  rw [bindParams.eq_def]
  simp only [trBlock]
  erw [helperHit h]
  rfl

private theorem inlineAt (h : Reads st) (k : Nat)
    (hit : bindParams k .empty Δ (stepCx st) (helperCx st) helper.params [.def_ 0] [.int]
      [.mk none arg] helper.body = .ok ⟨.bool,called⟩) :
    inlineFn (k+1) .empty Δ (stepCx st) "State::hc_nxt" (some ⟨.int,present⟩)
      (some recv) [.mk none arg] = .ok ⟨.bool,called⟩ := by
  let cx := stepCx st
  have lay : cx.lay (.def_ 0) = .ok .int := by rw [Cx.lay]; erw [h.layout.lay]; rfl
  have decl : cx.st.fnDefs.get? "State::hc_nxt" = some (helper,0) := h.decl
  have sig : cx.st.callables.get? "State::hc_nxt" =
      some (.fn [.def_ 0,.def_ 0] .bool) := h.signature
  have ret : cx.lay .bool = .ok .bool := rfl
  change inlineFn (k+1) .empty Δ cx "State::hc_nxt" (some ⟨.int,present⟩)
    (some recv) [.mk none arg] = _
  rw [inlineFn.eq_def]
  simp only [decl,sig,List.mapM_cons,List.mapM_nil,lay,ret,Bind.bind,Except.bind,pure,Except.pure]
  have pureFn : (helper.kind == _root_.Surface.FnKind.action) = false := rfl
  have home : (0 != cx.unit) = false := rfl
  have recur : cx.recs.lookup "State::hc_nxt" = none := rfl
  simp only [pureFn,Bool.false_eq_true,↓reduceIte,natDest,pure,Except.pure,home,
    Bool.and_false,Bool.false_and,recur]
  have fresh : cx.active.contains "State::hc_nxt" = false := rfl
  have has : helper.selfParam = some ⟨.move,⟨682,686⟩⟩ := rfl
  simp only [fresh,has,present,Bool.false_eq_true,↓reduceIte,List.drop_succ_cons,List.drop_zero]
  erw [hit]
  simp only [tryTranslation,helper]
  split <;> rfl

theorem inlineHelper (h : Reads st) :
    inlineFn 992 .empty Δ (stepCx st) "State::hc_nxt" (some ⟨.int,present⟩)
      (some recv) [.mk none arg] = .ok ⟨.bool,called⟩ :=
  inlineAt h 991 (boundHelper h)

theorem invokeHit (h : Reads st) :
    tr 994 .empty Δ (stepCx st) invoke = .ok ⟨.bool,called⟩ := by
  let cx := stepCx st
  have checked : cx.checkTy recv.sp = .ok (.def_ 0) := by
    have r : st.tyAt.get? (0,recv.sp.lo,recv.sp.hi) = some (.def_ 0) := h.receiverTy
    rw [Cx.checkTy,h.layout.read cx rfl rfl,r]; rfl
  have hit : tr 992 .empty Δ cx recv = .ok ⟨.int,present⟩ :=
    localTerm (cx := cx) (x := "s") (v := "self") (k := 990) h rfl ⟨1124,1125⟩
      h.receiver rfl rfl
  have method : cx.resAtRec cx.unit ⟨1126,1132⟩ = some (.fn "State::hc_nxt") := by
    rw [Cx.resAtRec,show cx.st.monoRes = ∅ from h.mono]
    have eq : cx.st.resAt.get? (cx.unit,1126,1132) = some (.fn "State::hc_nxt") := h.method
    rw [eq]; simp
  change tr 994 .empty Δ cx invoke = _
  unfold invoke
  rw [tr.eq_def]
  simp only [h.layout.wantAt cx rfl]
  rw [trMethod.eq_def]
  have clear : readsHandler cx (.def_ 0) = .ok () := by
    simp only [readsHandler,show cx.st.opaqueTys = [] from h.layout.clear]; rfl
  simp only [checked,clear,Bind.bind,Except.bind,ident]
  erw [hit]
  simp only [method]
  erw [inlineHelper h]; rfl

theorem changeHit (h : Reads st) :
    tr 994 .empty Δ (stepCx st) changed = .ok ⟨.bool,changes⟩ := by
  have l := localField (cx := stepCx st) (env := Δ) (v := "next")
    (k := 988) h rfl h.afterStep rfl rfl
  have r := localField (cx := stepCx st) (env := Δ) (v := "self")
    (k := 987) h rfl h.beforeStep rfl rfl
  exact compareInt true ⟨1142,1157⟩ (cx := stepCx st) h.layout (l := later.after bounds "next")
    (r := earlier.after bounds "s") (noBits h.layout rfl h.afterStep.ty (.inl rfl))
    (noBits h.layout rfl h.beforeStep.ty (.inl rfl)) l (asInt r)

end Pipeline.Surface.Tr.LiveClock
