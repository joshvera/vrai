import Pipeline.Surface.Tr.CarTalk.Body

/-! The outer pow inlines. The self-call sees pow on the stack, so it
introduces a recursive function over the argument pair. Inside that function
the same source call resolves directly to the recursive variable. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA

abbrev closed : TyEnv := fun _ => none
abbrev pairTy := Ty.pair .int .int
abbrev funcs := FnTyEnv.empty.extend "pow" pairTy .int
abbrev outside := (closed.extend "pow.base" .int).extend "pow.exp" .int
abbrev pairEnv := outside.extend "$args:0:$" pairTy
abbrev inside := (pairEnv.extend "$.base" .int).extend "$.exp" .int

def root (st : Check.St) : Cx :=
  { st, unit := 0, key := "model_1_prints", fn := "model_1_prints", stack := ["model_1_prints"] }
def start (st : Check.St) : Cx :=
  { st, unit := 0, key := "pow", fn := "pow", stack := ["pow","model_1_prints"] }
def outer (st : Check.St) := ((start st).bind "base").bind "exp"
def recursive (st : Check.St) : Cx :=
  { st, unit := 0, key := "pow", fn := "$", stack := ["pow","pow","model_1_prints"],
    recs := [("pow",pairTy,.int)] }
def inner (st : Check.St) := ((recursive st).bind "base").bind "exp"

def base (Φ : FnTyEnv) : Tm Φ outside .int := ⟨.var "pow.base",.var rfl⟩
def exponent (Φ : FnTyEnv) : Tm Φ outside .int := ⟨.var "pow.exp",.var rfl⟩
def x : Tm funcs inside .int := ⟨.var "$.base",.var rfl⟩
def y : Tm funcs inside .int := ⟨.var "$.exp",.var rfl⟩
def outerVars (st : Check.St) (Φ : FnTyEnv) : Locals (outer st) Φ outside :=
  ⟨base Φ,exponent Φ,"pow.base","pow.exp",rfl,rfl,rfl,rfl,rfl⟩
def innerVars (st : Check.St) : Locals (inner st) funcs inside :=
  ⟨x,y,"$.base","$.exp",rfl,rfl,rfl,rfl,rfl⟩

def Power.applySelf {Γ : TyEnv} (p : Power) (a b : Tm funcs Γ .int) : Tm funcs Γ .int :=
  ⟨.call "pow" (p.args a b).e,.call rfl (p.args a b).ok⟩

def Power.unpacked (p : Power) : Tm funcs pairEnv .int :=
  let pair : Tm funcs pairEnv pairTy := ⟨.var "$args:0:$",.var rfl⟩
  let under : Tm funcs (pairEnv.extend "$.base" .int) pairTy := ⟨.var "$args:0:$",.var rfl⟩
  Tm.letIn "$.base" (Tm.fst pair)
    (Tm.letIn "$.exp" (Tm.snd under) (p.step x y (p.applySelf x y)))

def Power.loop (p : Power) : Tm .empty outside .int :=
  Tm.letRec "pow" "$args:0:$" (a := pairTy) p.unpacked (p.applySelf (CarTalk.base funcs) (exponent funcs))

def Power.inlined (p : Power) := p.step (base .empty) (exponent .empty) p.loop

variable {st : Check.St} {p : Power} {k : Nat}

theorem bindOk {α β : Type} (a : α) (f : α → E β) : (Except.ok a >>= f) = f a := rfl

theorem Reads.selfCall (h : Reads p st) :
    tr (k+8) funcs inside (inner st) p.again = .ok ⟨.int,p.applySelf x y⟩ := by
  have a : Reads p (inner st).st := h
  apply a.call (s := ⟨1787,1790⟩) (l := ref "base" ⟨1791,1795⟩) (r := p.pred) rfl (by decide)
  unfold inlineFn
  rw [a.decl,a.signature]
  obtain ⟨l,r⟩ := a.packed (k := k) (innerVars st)
  have lay : (inner st).lay .int = .ok .int := rfl
  have kind : (p.fn.kind == _root_.Surface.FnKind.action) = false := rfl
  have free : p.fn.selfParam = none := rfl
  have recs : (inner st).recs.lookup "pow" = some (pairTy,.int) := rfl
  simp only [kind,free,Bool.false_eq_true,↓reduceIte,Option.isSome_none,Bool.false_and,
    List.mapM_cons,List.mapM_nil,lay,natDest,bindOk,pure,Except.pure,recs,
    List.zip_cons_cons,List.zip_nil_left,l,r]
  rfl

theorem Reads.unpackBody (h : Reads p st) :
    unpack (k+20) funcs pairEnv (recursive st) [.int,.int] "$args:0:$"
      [("$.base",some "base"),("$.exp",some "exp")] 0 .int p.fn.body = .ok p.unpacked := by
  have a : Reads p (inner st).st := h
  have step := a.body (k := k+3) (innerVars st) (h.selfCall (k := k))
  have block : trBlockAt (k+17) funcs inside (inner st) .int [] p.body =
      .ok (p.step x y (p.applySelf x y)) := by
    simp only [trBlockAt,trBlock,step]; rfl
  let pair : Tm funcs pairEnv pairTy := ⟨.var "$args:0:$",.var rfl⟩
  let under : Tm funcs (pairEnv.extend "$.base" .int) pairTy := ⟨.var "$args:0:$",.var rfl⟩
  simp only [unpack,Power.fn]
  change (do
    let b ← (do
      let c ← trBlockAt (k+17) funcs inside (inner st) .int [] p.body
      pure (Tm.letIn "$.exp" (Tm.snd under) c))
    pure (Tm.letIn "$.base" (Tm.fst pair) b)) = _
  rw [block]; rfl

theorem Reads.retry (h : Reads p st) :
    tr (k+23) .empty outside (outer st) p.again = .ok ⟨.int,p.loop⟩ := by
  have a : Reads p (outer st).st := h
  apply a.call (s := ⟨1787,1790⟩) (l := ref "base" ⟨1791,1795⟩) (r := p.pred) rfl (by decide)
  unfold inlineFn
  rw [a.decl,a.signature]
  obtain ⟨l,r⟩ := a.packed (k := k+15) (outerVars st funcs)
  have lay : (outer st).lay .int = .ok .int := rfl
  have kind : (p.fn.kind == _root_.Surface.FnKind.action) = false := rfl
  have free : p.fn.selfParam = none := rfl
  have recs : (outer st).recs.lookup "pow" = none := rfl
  have onStack : (outer st).active.contains "pow" = true := rfl
  simp only [kind,free,Bool.false_eq_true,↓reduceIte,Option.isSome_none,Bool.false_and,
    List.mapM_cons,List.mapM_nil,lay,natDest,bindOk,pure,Except.pure,recs,onStack,
    tryTranslation,List.zip_cons_cons,List.zip_nil_left]
  erw [l,r]
  -- The outer formals occupy the pow namespace, so the retry allocates $.
  have fresh : (outer st).freshScope "pow" = "$" := by
    simp [outer,start,Cx.freshScope,Cx.live,Cx.bind,Cx.bindVar,Cx.name]; rfl
  have zero : toString (0 : Nat) = "0" := by simp; rfl
  simp only [Cx.temp]
  rw [fresh,show (outer st).tempDepth = 0 from rfl,zero]
  change (do
    let b ← unpack (k+20) funcs pairEnv (recursive st) [.int,.int] "$args:0:$"
      [("$.base",some "base"),("$.exp",some "exp")] 0 .int p.fn.body
    pure (⟨.int,Tm.letRec "pow" "$args:0:$" (a := pairTy) b
      (p.applySelf (CarTalk.base funcs) (exponent funcs))⟩ : STm .empty outside)) = _
  rw [h.unpackBody]; rfl

end Pipeline.Surface.Tr.CarTalk
