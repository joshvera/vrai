import Pipeline.Surface.Tr.Whole.Paired.Model
import Pipeline.Surface.Tr.Whole.Paired.PetersonBodies

/-! peterson.two_procs. The concrete invariant survives once. The
abstract spec has only the generated types check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

namespace Peterson

def invRef : Whole2.Ref :=
  ⟨ident "State" 2397,ident "inv" 2404,⟨2397,2407⟩,⟨2397,2407⟩,
    ⟨2383,2393⟩,⟨2383,2409⟩,src_inv,0,"State::inv"⟩

def source : Source where
  rows := rows
  name := "two_procs"
  useSite := 2366
  root := ⟨actionRef "init" "State::init" 2297 src_init 0,
    actionRef "next" "State::next" 2321 src_next 0⟩
  imported := ⟨actionRef "init" "lock::State::init" 1385 Records.Lock.initial 1,
    actionRef "next" "lock::State::next" 1409 Records.Lock.later 1⟩
  specPath := ⟨[ident "lock" 2425,ident "main" 2431],⟨2425,2435⟩⟩
  via := ⟨ident "State" 2440,ident "as_lock" 2447,⟨2440,2454⟩,⟨2440,2454⟩,
    ⟨2414,2421⟩,⟨2414,2456⟩,src_as_lock,0,"State::as_lock"⟩
  refSpan := ⟨2425,2454⟩
  requestSpan := ⟨2414,2456⟩
  inv := some invRef
  flag := none

def target : Target :=
  ⟨S,initial,next,generated,some invariant,true,T,abstractInit,abstractNext,lockTypes,lockMap⟩

theorem admitted {st : Check.St} {g : Graph} (v : Valid source g st) :
    Admitted source g st target := by
  have h : Lookup rows st := v.tables
  have installed := v.tests invRef (List.mem_singleton_self _)
  have read : refFn st (Records.expr invRef) = .ok invRef.resolved := by
    simp only [refFn,Records.expr,refPath,Bind.bind,Except.bind,pure,Except.pure,
      pathKey,Whole2.Ref.path,installed.site,installed.table]
    rfl
  obtain ⟨t,ht,et⟩ := read_ok (safe h)
  have test : statePred st S (Records.expr invRef) = .ok t := by
    simp only [statePred,statePredIn,read,Bind.bind,Except.bind]
    exact ht
  refine complete v ⟨rfl,rfl,rfl,layout h,first h,later h,declaredTypes h,?_,?_,
    importedLayout h,importedInit h,importedNext h,specTypes h,image h⟩
  · change (([Records.expr invRef].mapM (statePred st S)).map (·.map (·.e))) = .ok [invariant]
    rw [List.mapM_cons,test,← et]
    rfl
  · change [Records.expr invRef].mapM (refName st) = .ok ["inv"]
    simp only [List.mapM_cons,refName,read,Bind.bind,Except.bind]
    rfl

end Peterson

end Pipeline.Surface.Tr.Fragment.Whole.Paired
