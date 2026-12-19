import Pipeline.Surface.Tr.Whole.Extension

/-! Experimental #248. A mixed instance, including the source spans of
scripts/whole_model.spock. Separate the raw frontend observations from
the proofs of selection and body coverage. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Example
open _root_.Surface Preservation Inventory
open Witness (path ident ty ref field ret methodRef)

def decl : StructItem :=
  ⟨ident "S" 7, [], [⟨ident "n" 11, ty "Int" 14, ⟨11,17⟩⟩], [], ⟨0,19⟩⟩

def arg : MixedActuals.Arg :=
  ⟨ident "x" 89,92,⟨89,95⟩,none,.shift 224 1 ⟨233,234⟩ ⟨224,234⟩⟩

def dom : Domains.Interval :=
  ⟨ident "x" 176, ⟨176,177⟩, ⟨176,177⟩, .lit 0 ⟨181,182⟩, .lit 2 ⟨185,186⟩, true,
    ⟨181,186⟩, ⟨176,186⟩⟩

def keys : Domains.Interval :=
  ⟨ident "x" 337, ⟨337,338⟩, ⟨337,338⟩, .lit 0 ⟨342,343⟩, .lit 10 ⟨346,348⟩, true,
    ⟨342,348⟩, ⟨337,348⟩⟩

def start : SFn :=
  ⟨false,.action,ident "start" 40,none,[],ty "S" 51,
    .mk [] (ret 55 65 (.mk (.int 0) ⟨62,63⟩)) ⟨53,67⟩,⟨33,67⟩,[]⟩

def put : SFn :=
  ⟨false,.action,ident "put" 79,Witness.receiver 83,[arg.param],ty "S" 100,
    .mk [] (ret 104 114 (ref "x" 111)) ⟨102,116⟩,⟨72,116⟩,[]⟩

def choose : SExpr := .mk (.any [dom.binder]
  (.block (.mk [] (ret 189 199 (ref "x" 196)) ⟨187,201⟩))) ⟨172,201⟩

def call := Composition.methodAt (ident "put" 220) ⟨215,219⟩ ⟨215,235⟩ [arg]

def step : SFn :=
  ⟨false,.action,ident "step" 128,Witness.receiver 133,[],ty "S" 142,
    .mk [] (.mk (.any [] (.arms [choose,call])) ⟨154,246⟩) ⟨144,252⟩,⟨121,252⟩,[]⟩

def allowed : SFn :=
  ⟨false,.fn,ident "allowed" 260,Witness.receiver 268,[],ty "Bool" 277,
    .mk [] (.mk (.bool true) ⟨284,288⟩) ⟨282,290⟩,⟨257,290⟩,[]⟩

def member : SExpr :=
  .mk (.binary .in_ (field 319) (.mk (.setOf (ref "x" 331) [keys.binder] none) ⟨329,350⟩)) ⟨319,350⟩

def safe : SFn :=
  ⟨false,.fn,ident "safe" 298,Witness.receiver 303,[],ty "Bool" 312,
    .mk [] member ⟨317,352⟩,⟨295,352⟩,[]⟩

def spec : SpecItem := ⟨ident "behavior" 360, [
  .set (ident "init" 371) (methodRef "start" 378 386) ⟨371,387⟩,
  .set (ident "next" 388) (methodRef "step" 395 402) ⟨388,403⟩], ⟨355,405⟩⟩

def settings : Entries := [
  .set (ident "constraints" 444) (.mk (.seq [methodRef "allowed" 459 469]) ⟨458,470⟩) ⟨444,471⟩,
  .set (ident "invariants" 476) (.mk (.seq [methodRef "safe" 490 497]) ⟨489,498⟩) ⟨476,499⟩,
  .set (ident "deadlock" 504) (.mk (.bool true) ⟨515,519⟩) ⟨504,520⟩]

def model : ModelItem := ⟨ident "demo" 412, none,
  .spec (path "behavior" 430) ⟨423,439⟩ :: settings, ⟨406,522⟩⟩

def file : SourceFile := ⟨"scripts/whole_model.spock",some "whole_model",⟨[
  .struct decl, .impl {
    ty := ident "S" 25, typeParams := [], traitPath := none, traitArgs := [],
    tyArgs := [], span := ⟨20,354⟩, items := [start,put,step,allowed,safe] },
  .spec spec, .model model]⟩⟩

def graph : Graph := ⟨file.path,"scripts",["demo"],[("demo",none)],[file]⟩

def paths : Paths :=
  let site := fun x lo hi => (⟨[ident "S" lo, ident x (lo+3)], lo, hi⟩ : _root_.Surface.Path)
  ⟨site "start" 378 386,site "step" 395 402,site "allowed" 459 469,site "safe" 490 497⟩

def source : Source :=
  let selected := fun f => (⟨["S",f.name.text],f⟩ : Binding)
  ⟨⟨selected start,selected step,selected allowed,selected safe⟩,⟨"S",[],[("n",.int)]⟩,leaf⟩

def input (st : Check.St) : Input := ⟨file,model,spec,[],settings,paths,source,0,st⟩

set_option maxRecDepth 4096 in
theorem plan : Plan file source model spec [] settings paths := by
  have i : settingIn spec.entries "init" = some (.mk (.path paths.init) ⟨378,386⟩) := rfl
  have n : settingIn spec.entries "next" = some (.mk (.path paths.next) ⟨395,402⟩) := rfl
  have c : settingIn model.entries "constraints" =
      some (.mk (.seq [methodRef "allowed" 459 469]) ⟨458,470⟩) := rfl
  have a : settingIn model.entries "invariants" =
      some (.mk (.seq [methodRef "safe" 490 497]) ⟨489,498⟩) := rfl
  refine ⟨?_,⟨⟨path "behavior" 430,⟨423,439⟩,rfl,rfl⟩,.inr (.refl _),.refl _⟩,?_,
    ⟨setting_path (pred := false) i rfl,setting_path (pred := false) n rfl,
      setting_path (pred := true) (loc := ⟨459,469⟩) c rfl,
      setting_path (pred := true) (loc := ⟨490,497⟩) a rfl,rfl,rfl,rfl,rfl⟩,
    ⟨_,i⟩,⟨_,n⟩,⟨_,⟨459,469⟩,c,rfl⟩,⟨_,⟨490,497⟩,a,rfl⟩,?_⟩
  · refine ⟨⟨path "behavior" 430,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,by decide⟩,?_,?_,?_,?_⟩ <;>
      refine ⟨⟨some (ident "S" 25),?_,rfl⟩,fun _ => rfl,.inr rfl⟩ <;>
      simp [file,headers,source]
  · refine ⟨⟨355,403,by decide,rfl,by decide⟩,⟨406,520,by decide,rfl,by decide⟩,
      .inl (by decide),?_⟩
    intro f mem
    simp [file,Syntax.functions] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact ⟨.inl (by decide),.inl (by decide)⟩
  · intro e hit
    change some (.mk (.bool true) ⟨515,519⟩ : SExpr) = some e at hit
    exact ⟨_,(Option.some.inj hit).symm⟩

def target : InlineResolution.Target := ⟨"S::put", put, 0⟩

def caller (st : Check.St) := context (input st) source.next
def predCx (st : Check.St) := context (input st) source.invariant

/-- All five builder runs are on source syntax. The helper uses its own
activation. The finite choice and comprehension each bind their own x. -/
def built (st : Check.St) : Bool :=
  let cx := caller st
  let z := Composition.scopeAfter (Composition.initialScope cx target) [arg]
  let test := predCx st
  (Builder.build 0 "n" (cx.bind "x") (Γ.extend (cx.name "x") .int) 16 994 []
    (ret 189 199 (ref "x" 196))).isSome &&
  (Builder.build 0 "n" z.callee z.env 16 23 [] (ret 104 114 (ref "x" 111))).isSome &&
  (Builder.scalar 0 "n" (context (input st) source.constraint) Γ [] .bool 16 998
    (.mk (.bool true) ⟨284,288⟩)).isSome &&
  (Builder.scalar 0 "n" test Γ [] .int 16 995 (field 319)).isSome &&
  (Builder.scalar 0 "n" (test.bind "x") (Γ.extend (test.name "x") .int) [] .int 16 993
    (ref "x" 331)).isSome

structure Tables (st : Check.St) : Prop where
  identity : Identity st file model
  plain : NamedLt.Plain st
  root : st.units[0]!.pre = ""
  entries : st.model.entries = model.entries
  useSpec : st.specs.get? "behavior" = some (spec,0)
  refs : paths.Resolved st
  init : st.fnDefs.get? "S::start" = some (start,0)
  next : st.fnDefs.get? "S::step" = some (step,0)
  allow : st.fnDefs.get? "S::allowed" = some (allowed,0)
  inv : st.fnDefs.get? "S::safe" = some (safe,0)
  state : st.stateTy = some (.def_ 0)
  slot : st.types[0]? = some ⟨"S",Capture.state⟩
  unit : st.typeUnits[0]? = some 0
  initState : (initCx (input st)).tyAtRec 0 ⟨55,65⟩ = some (.def_ 0)
  initLit : (initCx (input st)).tyAtRec 0 ⟨62,63⟩ = some .int
  choice : Domains.Reads (caller st) dom
  helper : st.fnDefs.get? "S::put" = some (put,0)
  resolution : InlineResolution.Found (caller st) ⟨220,223⟩ "S::put"
  ordinary : (st.fxOps.lookup "S::put").isSome = false
  actual : arg.value.slots (caller st) 0
  sig : st.callables.get? "S::put" = some (.action [.def_ 0,.int] (.def_ 0))
  comprehension : Domains.Reads (predCx st) keys
  setTy : (predCx st).tyAtRec 0 ⟨329,350⟩ = some (.set .int)
  number : (predCx st).tyAtRec 0 ⟨319,325⟩ = some .int

set_option maxRecDepth 4096 in
theorem instanceOf {st} (run : Check.checkModel graph "demo" true = .ok st)
    (r : Tables st) (checks : built st = true) :
    Valid graph "demo" (input st) ∧ Covered Actions Tests (input st) := by
  simp only [built,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨choice,helper⟩,constraint⟩,query⟩,body⟩ := checks
  have one : Action (input st) source.next 997 choose :=
    .interval (k := 991) dom ⟨187,201⟩ ⟨172,201⟩ r.choice choice
  have site : Composition.Resolved (caller st) 0 (fun _ => some put) ⟨220,223⟩ target [arg] := by
    refine ⟨rfl,⟨r.helper,rfl⟩,r.resolution,r.ordinary,by change (["S::step"].contains "S::put") = false; decide,rfl,?_,?_⟩
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      exact r.actual
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      decide
  have two : Action (input st) source.next 997 call :=
    .call (k := 16) target [arg] (ident "put" 220) ⟨215,219⟩ ⟨215,235⟩ rfl
      ⟨ident "S" 25,by simp [file,headers,input,target],rfl,rfl,rfl,rfl⟩ site r.sig
      (param := ⟨.move,83,87⟩) rfl (ss := []) (tail := ret 104 114 (ref "x" 111))
      (outer := ⟨102,116⟩) rfl helper (by decide)
  have selected : Selection graph "demo" file model spec := ⟨rfl,rfl,by decide,rfl,rfl⟩
  refine ⟨⟨selected,r.identity,rfl,rfl,⟨decl,rfl,rfl⟩,rfl,plan,run,r.plain,r.root,r.entries,
    r.useSpec,r.refs,r.init,r.next,r.allow,r.inv,r.state,r.slot,r.unit⟩,
    ⟨path "S" 55,ident "n" 59,0,⟨62,63⟩,⟨55,65⟩,⟨53,67⟩,rfl,rfl,rfl,rfl,by decide,r.initState,r.initLit⟩,
    ⟨Cases.ChoiceList.anyAt ⟨154,246⟩ [choose,call],⟨⟨133,137⟩,⟨144,252⟩,rfl,rfl,rfl⟩,
      Action.arms (k := 997) _ ?_⟩,
    ⟨.mk (.bool true) ⟨284,288⟩,⟨⟨268,272⟩,⟨282,290⟩,rfl,rfl,rfl⟩,.inl constraint⟩,
    ⟨member,⟨⟨303,307⟩,⟨317,352⟩,rfl,rfl,rfl⟩,.inr ⟨keys,field 319,ref "x" 331,none,⟨329,350⟩,
      ⟨319,350⟩,rfl,r.comprehension,r.setTy,r.number,query,body,by simp⟩⟩⟩
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact one
  · exact two

end Pipeline.Surface.Tr.Fragment.Whole.Example
