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
  { unit := 0, fn := "test", st := {
    units := #[], model := default
    fnDefs := (∅ : Std.HashMap String (SFn × Nat)).insert "take" (takeFn,0)
    callables := (∅ : Std.HashMap String Check.Callable).insert "take" (.fn [.seq .int,.int] (.seq .int))
    resAt := (((∅ : Std.HashMap (Nat × Nat × Nat) Check.Res).insert (0,10,11) (.local_ "xs")).insert
      (0,13,14) (.local_ "n")).insert (0,20,21) (.fn "take")
    tyAt := ((((∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty).insert (0,10,11) (.seq .int)).insert
      (0,21,22) (.seq .int)).insert (0,23,24) (.seq .int)).insert (0,28,29) .bool } }

private def pushed : SExpr :=
  .mk (.method (.mk (.seq []) (s 21)) (ident "push" 25) [.mk none (lit 7 22)]) (s 23)
private def input := callAt (path "take" 20) (s 20) (s 27)
  [.mk none pushed,.mk none (lit 1 24)]
private def outer : TyEnv := fun _ => none
private def inner := (outer.extend "take.xs" (.seq .int)).extend "take.n" .int
private def own := ((enter ctx "take" 0).bind "xs").bind "n"
private def xs : Tm .empty inner (.seq .int) := ⟨.var "take.xs",.var rfl⟩
private def n : Tm .empty inner .int := ⟨.var "take.n",.var rfl⟩
private def value : Tm .empty outer (.seq .int) :=
  Tm.seqAppend (Tm.seqEmpty .int) (Tm.seqSingle (Tm.intLit 7))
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
  apply Form.method (k := 3) (e := .mk (.seq []) (s 21)) (m := s 25) (s := s 23)
    _ (.push (Tm.seqEmpty .int) (lit 7 22,Tm.intLit 7))
  · exact .emptySeq (by sites) (by sites)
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
    (.next (a := .seq) (k := 6) (own := enter ctx "take" 0) (x := ident "xs" 1) actual
      (.next (a := .int) (k := 5) (x := ident "n" 2) second (.done body)))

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

theorem recursive {cx : Cx} {p sp key f u slots a} (active : key ∈ cx.stack) :
    ¬ Resolved cx p sp key f u slots a := by
  intro h
  have hit : cx.stack.contains key = true := by simpa using active
  rw [h.fresh] at hit
  contradiction


/-- No branch of the fragment may bind an active key a second time. -/
theorem nested {cx : Cx} {p sp key f u slots a} :
    ¬ Resolved (enter cx key u) p sp key f u slots a :=
  recursive (by simp [enter])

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
