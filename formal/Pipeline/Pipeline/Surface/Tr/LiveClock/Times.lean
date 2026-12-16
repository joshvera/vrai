import Pipeline.Surface.Tr.LiveClock.Reads

/-! The quantified state closure. The temporal binder remains in scope
beside the state variable introduced by the closure. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock
open Fragment.Preservation.Domains (Interval)
open Std.Do

abbrev HoursEnv := RangeState.Closed.extend "all_times.n" .int
abbrev StateEnv := HoursEnv.extend "self" .int

def atTerm : T StateEnv .bool :=
  Tm.eq (τ := .int) ⟨.var "self",.var rfl⟩ ⟨.var "all_times.n",.var rfl⟩

def everyHour : TT .int RangeState.Closed :=
  ⟨.all "all_times.n" (bounds.domain (env := RangeState.Closed)).e (.always (.eventually (.state atTerm.e))),
    .all (bounds.domain (env := RangeState.Closed)).ok (.always (.eventually (.state atTerm.ok)))⟩

variable {st : Check.St}

def stateCx (st : Check.St) :=
  ((context st bounds allTimes).bind "n").bindVar "s" "self"

theorem stateClosure (h : Reads st) :
    trAt 1000 .empty StateEnv (stateCx st) .bool stateBody = .ok atTerm := by
  have l := localField (cx := stateCx st) (env := StateEnv) (v := "self")
    (k := 991) h rfl h.atState rfl rfl
  have r := localTerm (cx := stateCx st) (env := StateEnv) (v := "all_times.n")
    (x := "n") (k := 992) h rfl ⟨1359,1360⟩ h.n rfl rfl
  exact bracedBool h ⟨1349,1362⟩ (compareInt false ⟨1351,1360⟩ (cx := stateCx st)
    h.layout (l := hour.after bounds "s") (r := varRef "n" ⟨1359,1360⟩)
    (noBits h.layout rfl h.atState.ty (.inl rfl)) (noBits h.layout rfl h.nTy (.inr rfl))
    l (asInt r))

theorem hourDomain (h : Reads st) :
    binderDom 1000 .empty RangeState.Closed (context st bounds allTimes) ⟨1292,1293⟩ hours.domain =
      .ok (⟨.set .int,bounds.domain⟩,.int,false) := by
  let cx := context st bounds allTimes
  have lo := literal (cx := cx) (n := 1) (sp := ⟨1297,1298⟩) (k := 996) (env := RangeState.Closed)
    h.layout rfl h.lo
  have hi := literal (cx := cx) (n := 12) (sp := ⟨1301,1303⟩) (k := 996) (env := RangeState.Closed)
    h.layout rfl h.hi
  change binderDom 1000 .empty RangeState.Closed cx ⟨1292,1293⟩ hours.domain = _
  rw [binderDom]
  have pat : cx.patTyRec cx.unit ⟨1292,1293⟩ = some .int := h.pat
  simp only [hours,Interval.domain,Fragment.Preservation.Domains.Endpoint.expr,pat]
  rw [tr.eq_def]
  simp only [h.layout.wantAt cx rfl]
  unfold lit at lo hi
  rw [lo,hi]; rfl

theorem allHours (h : Reads st) :
    trTemp st .int 400 RangeState.Closed (context st bounds allTimes) (quantified hours) =
      .ok everyHour := by
  let cx := context st bounds allTimes
  have body : trTemp st .int 398 HoursEnv (cx.bind "n") stateFormula =
      .ok ⟨.always (.eventually (.state atTerm.e)),.always (.eventually (.state atTerm.ok))⟩ := by
    simp only [stateFormula,unaryCall,varRef,path,trTemp,ident,Bind.bind,Except.bind]
    erw [stateClosure h]; rfl
  unfold quantified
  rw [trTemp.eq_def]
  simp only [Interval.binder,Bind.bind,Except.bind,pure,Except.pure]
  have dom : binderDom 1000 .empty RangeState.Closed cx hours.pat.sp hours.domain =
      .ok (⟨.set .int,bounds.domain⟩,.int,false) := hourDomain h
  rw [dom]
  change (do
    let t ← trTemp st .int 399 HoursEnv (cx.bind "n")
      (.mk (.quant .all [] (.mk [] stateFormula ⟨1304,1374⟩)) ⟨1288,1374⟩)
    return (⟨.all "all_times.n" (bounds.domain (env := RangeState.Closed)).e t.φ,
      .all (bounds.domain (env := RangeState.Closed)).ok t.ok⟩ : TT .int RangeState.Closed)) = _
  rw [trTemp.eq_def]
  simp only [Bind.bind,Except.bind,pure,Except.pure,body]
  rfl

end Pipeline.Surface.Tr.LiveClock
