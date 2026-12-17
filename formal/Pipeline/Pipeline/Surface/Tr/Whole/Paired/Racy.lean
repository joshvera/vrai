import Pipeline.Surface.Tr.Whole.Paired.Model
import Pipeline.Surface.Tr.Whole.Paired.RacyBodies

/-! increment_racy.two_threads. The lost update is a behavior of this
model. Translation success leaves refinement validity open. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

namespace Racy

def source : Source where
  rows := rows
  name := "two_threads"
  useSite := 1851
  root := ⟨actionRef "init" "State::init" 1780 src_init 0,
    actionRef "next" "State::next" 1804 src_next 0⟩
  imported := ⟨actionRef "init" "increment_abstract::State::init" 670 Records.Threads.first 1,
    actionRef "next" "increment_abstract::State::next" 694 Records.Threads.later 1⟩
  specPath := ⟨[ident "increment_abstract" 1879,ident "main" 1899],⟨1879,1903⟩⟩
  via := ⟨ident "State" 1908,ident "as_abstract" 1915,⟨1908,1926⟩,⟨1908,1926⟩,
    ⟨1868,1875⟩,⟨1868,1928⟩,src_as_abstract,0,"State::as_abstract"⟩
  refSpan := ⟨1879,1926⟩
  requestSpan := ⟨1868,1928⟩
  inv := none
  flag := some ⟨⟨1933,1941⟩,⟨1944,1949⟩,⟨1933,1950⟩,false⟩

def target : Target :=
  ⟨S,initial,next,generated,none,false,T,abstractInit,abstractNext,checkKeys pcs,mapExpr⟩

theorem admitted {st : Check.St} {g : Graph} (v : Valid source g st) :
    Admitted source g st target := by
  have h : Lookup rows st := v.tables
  exact complete v ⟨rfl,rfl,rfl,layout h,first h,later h,declaredTypes h,rfl,rfl,
    importedLayout h,importedInit h,importedNext h,specTypes h,image h⟩

end Racy

end Pipeline.Surface.Tr.Fragment.Whole.Paired
