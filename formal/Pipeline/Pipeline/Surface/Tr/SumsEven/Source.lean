import Pipeline.Surface.Tr.RangeState.Terms

/-! Experimental F0019 / #248. A stateless family with a model constant,
an inclusive quantifier and a pure call. Keep the parser's original sites.
The two integer literals vary independently. -/

namespace Pipeline.Surface.Tr.SumsEven
open _root_.Surface TypedTLA RangeState

structure Inputs where
  limit : Int
  divisor : Int

def mc : Inputs := ⟨1000000,2⟩

def ty (s : String) (sp : Span) : _root_.Surface.TypeExpr := .mk (.path (path s sp) []) sp
def ref (s : String) (sp : Span) : SExpr := .mk (.path (path s sp)) sp

def decl : ConstItem :=
  ⟨ident "MAX_NAT" ⟨325,332⟩,ty "Int" ⟨334,337⟩,none,⟨319,338⟩⟩

def Inputs.value (p : Inputs) := lit p.limit ⟨638,647⟩

def Inputs.test (p : Inputs) : SExpr :=
  bin .eq (bin .rem (ref "x" ⟨370,371⟩) (lit p.divisor ⟨374,375⟩) ⟨370,375⟩)
    (lit 0 ⟨379,380⟩) ⟨370,380⟩

def Inputs.helper (p : Inputs) : SFn :=
  { isSpec := false, kind := .fn, name := ident "even" ⟨343,347⟩, selfParam := none,
    params := [.mk (ident "x" ⟨348,349⟩) (ty "Int" ⟨351,354⟩) ⟨348,354⟩],
    ret := ty "Bool" ⟨359,363⟩, body := .mk [] p.test ⟨364,382⟩, span := ⟨340,382⟩ }

def nonneg := bin .ge (ref "MAX_NAT" ⟨448,455⟩) (lit 0 ⟨459,460⟩) ⟨448,460⟩
def natural : SFn :=
  { isSpec := false, kind := .fn, name := ident "max_nat_is_natural" ⟨413,431⟩, selfParam := none,
    params := [],
    ret := ty "Bool" ⟨437,441⟩, body := .mk [] nonneg ⟨442,462⟩, span := ⟨410,462⟩ }

def interval : SExpr :=
  .mk (.range (lit 0 ⟨576,577⟩) (ref "MAX_NAT" ⟨580,587⟩) true) ⟨576,587⟩
def binder : SBinder :=
  .mk (.mk (.path (path "x" ⟨571,572⟩)) ⟨571,572⟩) (.in_ interval) ⟨571,587⟩
def double := bin .add (ref "x" ⟨595,596⟩) (ref "x" ⟨599,600⟩) ⟨595,600⟩
def call : SExpr := .mk (.call (ref "even" ⟨590,594⟩) [.mk none double]) ⟨590,601⟩
def allEven : SExpr := .mk (.quant .all [binder] (.mk [] call ⟨588,603⟩)) ⟨567,603⟩
def t1 : SFn :=
  { isSpec := false, kind := .fn, name := ident "t1" ⟨548,550⟩, selfParam := none,
    params := [],
    ret := ty "Bool" ⟨556,560⟩, body := .mk [] allEven ⟨561,605⟩, span := ⟨545,605⟩ }

def firstRef := ref "max_nat_is_natural" ⟨668,686⟩
def secondRef := ref "t1" ⟨688,690⟩
def Inputs.entries (p : Inputs) : List _root_.Surface.ModelEntry :=
  [.const (ident "MAX_NAT" ⟨628,635⟩) p.value ⟨622,648⟩,
   .set (ident "assumptions" ⟨653,664⟩) (.mk (.seq [firstRef,secondRef]) ⟨667,691⟩) ⟨653,692⟩]

def Inputs.model (p : Inputs) : ModelItem :=
  ⟨ident "mc" ⟨613,615⟩,none,p.entries,⟨607,694⟩⟩

def Inputs.file (p : Inputs) : SourceFile :=
  ⟨"specs/sums_even.spock",some "sums_even",
    ⟨[.const decl,.fn p.helper,.fn natural,.fn t1,.model p.model]⟩⟩

def integers : List (Nat × Nat) :=
  [(370,371),(374,375),(370,375),(379,380),(448,455),(459,460),
   (576,577),(580,587),(595,596),(599,600),(638,647)]

/-- Only effective settings, declarations and recording checker facts.
In particular both constant reads must resolve to the model's binding. -/
structure Tables (p : Inputs) (st : Check.St) : Prop where
  entries : st.model.entries = p.entries
  effects : st.effects = []
  want : st.wantAt.isEmpty = true
  monoWant : st.monoWant.isEmpty = true
  monoTy : st.monoTy.isEmpty = true
  monoRes : st.monoRes.isEmpty = true
  monoPat : st.monoPat.isEmpty = true
  ints : ∀ s ∈ integers, st.tyAt.get? (0,s) = some .int
  pat : st.patTy.get? (0,571,572) = some .int
  constant : st.consts.get? "MAX_NAT" = some ⟨decl,0,some p.value,0,true⟩
  bound : st.resAt.get? (0,448,455) = some (.const "MAX_NAT")
  upper : st.resAt.get? (0,580,587) = some (.const "MAX_NAT")
  param : st.resAt.get? (0,370,371) = some (.local_ "x")
  left : st.resAt.get? (0,595,596) = some (.local_ "x")
  right : st.resAt.get? (0,599,600) = some (.local_ "x")
  callee : st.resAt.get? (0,590,594) = some (.fn "even")
  signature : st.callables.get? "even" = some (.fn [.int] .bool)
  helper : st.fnDefs.get? "even" = some (p.helper,0)
  first : st.resAt.get? (0,668,686) = some (.fn "max_nat_is_natural")
  second : st.resAt.get? (0,688,690) = some (.fn "t1")
  naturalDef : st.fnDefs.get? "max_nat_is_natural" = some (natural,0)
  t1Def : st.fnDefs.get? "t1" = some (t1,0)

end Pipeline.Surface.Tr.SumsEven
