import Lean
import Pipeline.Surface.Tr.Calls.Comprehensions

/-! F0019 / #248. A resolved helper applied to a computed collection.
The observations compare exact typed terms, including binder order. -/

namespace Pipeline.Surface.Tr.Fragment.Calls.Controls
open _root_.Surface TypedTLA

private def s (i : Nat) : Span := ⟨i,i+1⟩
private def ident (x : String) (i : Nat) : Ident := ⟨x,s i⟩
private def path (x : String) (i : Nat) : _root_.Surface.Path := ⟨[ident x i],s i⟩
private def ref (x : String) (i : Nat) : SExpr := .mk (.path (path x i)) (s i)
private def lit (n : Int) (i : Nat) : SExpr := .mk (.int n) (s i)
private def intTy : _root_.Surface.TypeExpr := .mk (.path (path "Int" 3) []) (s 3)
private def seqTy : _root_.Surface.TypeExpr := .mk (.path (path "Seq" 4) [intTy]) (s 4)

private def slice : SExpr :=
  .mk (.method (ref "xs" 10) (ident "slice" 11)
    [.mk none (lit 0 12),.mk none (ref "n" 13)]) (s 14)

private def takeFn : SFn :=
  { isSpec := false, kind := .fn, name := ident "take" 0, selfParam := none,
    params := [.mk (ident "xs" 1) seqTy (s 1),.mk (ident "n" 2) intTy (s 2)],
    ret := seqTy, body := .mk [] slice (s 15), span := s 16 }

private def ctx : Cx :=
  { unit := 0, fn := "init", locals := [("seed","init.seed")], st := {
    units := #[], model := default
    fnDefs := (∅ : Std.HashMap String (SFn × Nat)).insert "take" (takeFn,0)
    callables := (∅ : Std.HashMap String Check.Callable).insert "take" (.fn [.seq .int,.int] (.seq .int))
    resAt := ((((∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,10,11) (.local_ "xs")).insert
      (0,13,14) (.local_ "n")).insert (0,20,21) (.fn "take")).insert (0,21,22) (.local_ "seed")
    tyAt := ((((∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,10,11) (.seq .int)).insert
      (0,21,22) (.seq .int)).insert (0,23,24) (.seq .int)).insert (0,28,29) .bool } }

/-- The caller declares `let seed: Seq<Int> = []` before the call. -/
private def pushed : SExpr :=
  .mk (.method (ref "seed" 21) (ident "push" 25) [.mk none (lit 7 22)]) (s 23)
private def input := callAt (path "take" 20) (s 20) (s 27)
  [.mk none pushed,.mk none (lit 1 24)]
private def outer : TyEnv := TyEnv.extend (fun _ => none) "init.seed" (.seq .int)
private def seed : Tm .empty outer (.seq .int) := ⟨.var "init.seed",.var rfl⟩
private def inner := (outer.extend "take.xs" (.seq .int)).extend "take.n" .int
private def own := ((enter ctx "take" 0).bind "xs").bind "n"
private def xs : Tm .empty inner (.seq .int) := ⟨.var "take.xs",.var rfl⟩
private def n : Tm .empty inner .int := ⟨.var "take.n",.var rfl⟩
private def value : Tm .empty outer (.seq .int) :=
  Tm.seqAppend seed (Tm.seqSingle (Tm.intLit 7))
private def wrap (body : Tm .empty inner (.seq .int)) : Term outer :=
  ⟨_,Tm.letIn "take.xs" value (Tm.letIn "take.n" (Tm.intLit 1) body)⟩

local macro "sites" : tactic => `(tactic|
  simp [Std.HashMap.getElem_insert, Std.HashMap.getElem?_insert, Slot.source, Cx.tyAtRec, Cx.resAtRec, Cx.wantAtRec,
    bvAt, ctx, own, Cx.bind, Cx.bindVar, enter, path, ident, s, ref, _root_.Surface.Expr.sp])

private theorem body : Form own inner 5 slice ⟨_,Tm.seqSlice xs (Tm.intLit 0) n⟩ := by
  apply Form.method (k := 2) (e := ref "xs" 10) (m := s 11) (s := s 14)
    _ (.slice xs (lit 0 12,Tm.intLit 0) (ref "n" 13,n))
  · exact .localVar (x := "xs") (v := "take.xs") (by sites) (by sites) rfl rfl
  · simp
    exact ⟨.int 0 (by sites) (by sites),.localVar (x := "n") (v := "take.n") (by sites) (by sites) rfl rfl⟩
  · exact ⟨by sites,by sites,by sites,trivial⟩

private theorem actual : Form ctx outer 6 pushed ⟨_,value⟩ := by
  apply Form.method (k := 3) (e := ref "seed" 21) (m := s 25) (s := s 23)
    _ (.push seed (lit 7 22,Tm.intLit 7))
  · exact .localVar (x := "seed") (v := "init.seed") (by sites) (by sites) rfl rfl
  · simp
    exact .int 7 (by sites) (by sites)
  · exact ⟨by sites,by sites,by sites,trivial⟩

theorem composed :
    tr 12 .empty outer ctx input = .ok (wrap (Tm.seqSlice xs (Tm.intLit 0) n)) := by
  have h : Resolved ctx (path "take" 20) (s 27) "take" takeFn 0 [.seq,.int] .seq :=
    ⟨by sites,by sites,by sites,rfl,rfl,by sites,rfl,rfl⟩
  apply translate
  have second : Form ctx (outer.extend "take.xs" (.seq .int)) 5 (lit 1 24) ⟨_,Tm.intLit 1⟩ :=
    .int 1 (by sites) (by sites)
  exact .helper (k := 9) (fnSpan := s 20) (args := [.mk none pushed,.mk none (lit 1 24)]) h
    (.next (a := .seq) (k := 6) (own := enter ctx "take" 0) (x := ident "xs" 1)
      (enter_avoids ctx "take" 0 "xs") actual
      (.next (a := .int) (k := 5) (x := ident "n" 2) (enter_avoids ctx "take" 0 "n") second (.done body)))

theorem swapped :
    tr 12 .empty outer ctx input ≠ .ok (wrap (Tm.seqSlice xs n (Tm.intLit 0))) := by
  rw [composed]
  intro eq
  cases congrArg (fun t : Term outer => t.tm.e) (Except.ok.inj eq)

theorem wrongReceiver :
    tr 12 .empty outer ctx input ≠
      .ok (wrap (Tm.seqSlice (Tm.seqEmpty .int) (Tm.intLit 0) n)) := by
  rw [composed]
  intro eq
  cases congrArg (fun t : Term outer => t.tm.e) (Except.ok.inj eq)

/-- Fairness binds x at fair.x. The first formal has the same spelling
and type, but the second argument must still read the caller's 7. -/
private def secondFn (key : String) : SFn :=
  { isSpec := false, kind := .fn, name := ident key 30, selfParam := none,
    params := [.mk (ident "x" 31) intTy (s 31),.mk (ident "y" 32) intTy (s 32)],
    ret := intTy, body := .mk [] (ref "y" 33) (s 34), span := s 35 }

private def caller (key : String) : Cx :=
  { unit := 0, fn := "fair", self := some "self", locals := [("x","fair.x")], st := {
    units := #[], model := default
    fnDefs := (∅ : Std.HashMap String (SFn × Nat)).insert key (secondFn key,0)
    callables := (∅ : Std.HashMap String Check.Callable).insert key (.fn [.int,.int] .int)
    resAt := (((∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,33,34) (.local_ "y")).insert
      (0,36,37) (.fn key)).insert (0,38,39) (.local_ "x") } }

private def env := TyEnv.extend (fun _ => none) "fair.x" .int
private def args : List SArg := [.mk none (lit 1 37),.mk none (ref "x" 38)]
private def values := ValEnv.extend (fun _ => none) "fair.x" (.int 7)

theorem laterReadsCaller :
    (tr 12 .empty env (caller "pick") (callAt (path "pick" 36) (s 36) (s 39) args)).map
      (fun t => evalM elabCfg .empty values t.tm.e) = .ok (.ok (.int 7)) := by
  let mid := env.extend "pick.x" .int
  let read : Tm .empty mid .int := ⟨.var "fair.x",.var rfl⟩
  let result : Tm .empty (mid.extend "pick.y" .int) .int := ⟨.var "pick.y",.var rfl⟩
  have site : Resolved (caller "pick") (path "pick" 36) (s 39) "pick"
      (secondFn "pick") 0 [.int,.int] .int := by
    constructor <;> first | rfl | simp [caller, Cx.wantAtRec, Cx.resAtRec, path, s,
      Slot.source, Std.HashMap.getElem_insert]
  have built : Form (caller "pick") env 12 (callAt (path "pick" 36) (s 36) (s 39) args)
      ⟨_,Tm.letIn "pick.x" (Tm.intLit 1) (Tm.letIn "pick.y" read result)⟩ := by
    refine .helper (k := 9) site
      (.next (a := .int) (k := 6) (x := ident "x" 31) (enter_avoids _ _ _ "x") (.int 1 ?_ ?_)
        (.next (a := .int) (k := 5) (x := ident "y" 32) (enter_avoids (caller "pick") "pick" 0 "y")
          (.localVar (x := "x") (v := "fair.x") ?_ ?_ rfl rfl)
          (.done (.localVar (x := "y") (v := "pick.y") ?_ ?_ rfl rfl))))
    all_goals simp [caller, enter, Cx.bind, Cx.bindVar, Cx.wantAtRec,
      Cx.resAtRec, Cx.tyAtRec, bvAt, path, ident, s, Std.HashMap.getElem_insert]
  rw [translate built]
  rfl

/-- Force the old, unadjusted prefix. It overwrites fair.x with 1
despite passing the recursion check. The new entry cannot do this. -/
theorem rejectsCapture {k body out} :
    ¬ Bindings (caller "fair") { enter (caller "fair") "fair" 0 with fn := "fair" } env k
      (secondFn "fair").params [.int,.int] args body out := by
  intro h
  have keep := h.preserves (x := ident "x" 31) (ty := intTy) (sp := s 31)
    (List.Mem.head _) (v := "fair.x") (Or.inl (List.Mem.head _)) values (.int 1)
  change some (Val.int 1) = some (Val.int 7) at keep
  contradiction

theorem recursive {cx : Cx} {p sp key f u slots a} (active : key ∈ cx.active) :
    ¬ Resolved cx p sp key f u slots a := by
  intro h
  have hit : cx.active.contains key = true := by simpa using active
  rw [h.fresh] at hit
  contradiction


/-- No branch of the fragment may bind an active key a second time. -/
theorem nested {cx : Cx} {p sp key f u slots a} :
    ¬ Resolved (enter cx key u) p sp key f u slots a :=
  recursive (by simp [enter, Cx.forCall, Cx.active])

theorem badType :
    tr 4 .empty outer ctx (.mk (.method (.mk (.bool true) (s 28)) (ident "tail" 25) []) (s 27))
      = .error "translator: not yet the method tail" := by
  have bad : tr 2 .empty outer ctx (.mk (.bool true) (s 28)) = .ok ⟨_,Tm.boolLit true⟩ :=
    translate (.bool true (by sites))
  have plain : ctx.wantAtRec ctx.unit (s 27) = none := by sites
  have read : ctx.tyAtRec ctx.unit (s 28) = some .bool := by sites
  have builtin : ctx.resAtRec ctx.unit (s 25) = none := by sites
  rw [tr,plain]
  simp only [trMethod,Cx.checkTy,_root_.Surface.Expr.sp,read,bad,ident,builtin]
  rfl

/-- Extensibility check. The added keys method consumes an update with
two independently translated arguments through the same composition rule. -/
theorem updatedKeys {cx : Cx} {Δ : TyEnv} {k : Nat} {base : SExpr}
    {v : Tm .empty Δ (.map .int .int)} {a b : Input Δ} {m u n sp : Span}
    (source : Form cx Δ (k+1) base ⟨_,v⟩)
    (key : Form cx Δ k a.1 ⟨_,a.2⟩) (value : Form cx Δ k b.1 ⟨_,b.2⟩)
    (first : Site cx base m u (.map .int .int))
    (second : Site cx (.mk (.method base ⟨"update",m⟩ (positional [a,b])) u)
      n sp (.map .int .int)) :
    tr (k+5) .empty Δ cx
      (.mk (.method (.mk (.method base ⟨"update",m⟩ (positional [a,b])) u) ⟨"keys",n⟩ []) sp) =
        .ok ⟨_,Tm.mapDom (Tm.mapUpdate v a.2 b.2)⟩ := by
  have updated := Form.method (k := k) first (.update v a b) source (by simp; exact ⟨key,value⟩)
  exact translate (.method (k := k+2) second (.keys _) updated (by simp))

private def audited : List Lean.Name := [
  ``integerAt, ``applyMethod, ``Slot.layout, ``Slot.layouts, ``destination, ``ofSpec,
  ``bindNext, ``invoke, ``translate, ``translateWP, ``withReceiver, ``imageMin,
  ``Cx.freshScope_avoids, ``Cx.quantVar_avoids, ``enter_avoids,
  ``Bindings.preserves, ``laterReadsCaller, ``rejectsCapture,
  ``composed, ``swapped, ``wrongReceiver, ``recursive, ``nested, ``badType, ``updatedKeys]

#eval show Lean.CoreM Unit from do
  for name in audited do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"
  IO.println s!"Verified {audited.length} call axiom reports"

end Pipeline.Surface.Tr.Fragment.Calls.Controls
