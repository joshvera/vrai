import Pipeline.Surface.Tr.Whole.Records.BodyStmtArguments
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhs

/-! F0019, #440. Recover the receiver, ordered arguments and callee of a
bound action. The scanner and checker use different depths, but both
drop the same receiver from the parameter list. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St ActionCall V)
open BodyLimits (RequestRoots ScanCx splitRun)
open BodyLimits.Failure (visit actionBody callScope destination inlineAction)
open BodyHistory (bindRun)

variable {st b z m : St} {rs : RequestRoots st} {Γ Δ : TyEnv} {c : Cx} {a : ScanCx}
  {d j : Nat} {call : ActionCall} {recv : Option SExpr} {args : List Arg}
  {f : FnItem} {home : Nat} {ps : List Check.Ty} {e : SExpr}

namespace Invoke

def params (call : ActionCall) (recv : Option SExpr) :=
  if recv.isSome then call.params.tail else call.params

structure Visits (a : ScanCx) (j : Nat) (call : ActionCall) (recv : Option SExpr)
    (args : List Arg) (f : FnItem) (home : Nat) : Prop where
  receiver : ∀ x, recv = some x → visit 999 a j (.value x) = .ok ()
  actuals : ∀ label x t i, ((Arg.mk label x,t),i) ∈ (args.zip (params call recv)).zipIdx →
    destination 999 a (j-1-i) t x = .ok ()
  body : visit 999 (callScope a call.key f home) (j-1-args.length) (.block true f.body) = .ok ()

theorem visits (seen : InlineScan c j call recv args)
    (item : c.st.fnDefs.get? call.key = some (f,home))
    (sig : c.st.callables.get? call.key = some (.action call.params call.state)) :
    ∃ a : ScanCx, a.toCx = scanCx c ∧ Visits a j call recv args f home := by
  have form := (seen.checks item sig).receiver
  obtain ⟨a,pos,ha,pass⟩ := seen
  have caller : a.st = c.st := (congrArg Cx.st ha).trans rfl
  rw [← caller] at sig item
  rw [inlineAction item sig] at pass
  obtain ⟨_,_,rest⟩ := splitRun pass
  dsimp only at rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  obtain ⟨_,_,rest⟩ := splitRun rest
  have both : (∀ x, recv = some x → visit 999 a j (.value x) = .ok ()) ∧
      actionBody 999 a (j+1) call.key f home args call.params = .ok () := by
    split at rest
    · obtain ⟨_,read,body⟩ := splitRun rest
      split at body <;> try contradiction
      exact ⟨by intro _ h; cases h; exact read,body⟩
    · split at rest <;> try contradiction
      rename_i miss _
      exact ⟨fun x eq => (miss x eq).elim,rest⟩
  obtain ⟨receiver,body⟩ := both
  unfold actionBody at body
  obtain ⟨_,ordered,block⟩ := splitRun body
  refine ⟨a,ha,receiver,?_,block⟩
  intro label x t i mem
  have drop : call.params.drop f.selfParam.toList.length = params call recv := by
    unfold params
    rw [form]
    cases f.selfParam <;> simp
  unfold BodyLimits.Failure.actionArgs at ordered
  rw [drop] at ordered
  generalize (args.zip (params call recv)).zipIdx = pairs at ordered mem
  induction pairs with
  | nil => contradiction
  | cons pair pairs ih =>
    obtain ⟨⟨⟨label',y⟩,u⟩,k⟩ := pair
    rw [List.forIn_cons] at ordered
    obtain ⟨_,head,rest⟩ := splitRun ordered
    obtain ⟨_,ok,next⟩ := splitRun head
    cases next
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq; exact ok
    · exact ih rest mem

/-- The actual state before every argument is determined by the
preceding checker calls, including instance creation in any argument. -/
inductive Sequence (d : Nat) : St → List (Arg × Check.Ty) → St → Prop where
  | nil {s} : Sequence d s [] s
  | cons {b x t v u label rest z}
      (run : (Check.exprAt d x (some t)).run b = .ok (v,u))
      (more : Sequence d u rest z) : Sequence d b ((.mk label x,t) :: rest) z

private theorem positional (args : List Arg) {v} (run : (Check.positional args).run b = .ok (v,m)) :
    m = b := by
  unfold Check.positional at run
  induction args with
  | nil => cases run; rfl
  | cons arg args ih =>
    rw [List.forIn_cons] at run
    obtain ⟨label,x⟩ := arg
    cases label with
    | none => exact ih run
    | some => contradiction

theorem sequence {name sp vs}
    (run : (Check.callArgsAt d args ps name sp).run b = .ok (vs,m)) :
    Sequence (d-1) b (args.zip ps) m := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ n =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,pre,calls⟩ := bindRun run
    cases positional args pre
    split at calls
    · contradiction
    clear run pre
    generalize args.zip ps = pairs at calls ⊢
    induction pairs generalizing vs b with
    | nil => rw [List.mapM_nil] at calls; cases calls; exact .nil
    | cons pair pairs ih =>
      obtain ⟨⟨a,x⟩,ty⟩ := pair
      rw [List.mapM_cons] at calls
      obtain ⟨_,_,expr,rest⟩ := bindRun calls
      obtain ⟨_,_,next,ret⟩ := bindRun rest
      cases ret
      exact .cons expr (ih next)

private theorem preFrame {d x y pos tag vs name}
    (frame : Frame z Γ c) (write : (Check.noteRes pos tag).run m = .ok ((),z))
    (argsChecked : (Check.callArgsAt d args ps name x).run y = .ok (vs,m)) : Frame y Γ c := by
  have lex := ((BodyExpr.Lexical.step d).callArgsAt _ _ _ _).run argsChecked
  have note := (BodyExpr.Lexical.Safe.noteRes _ _).run write
  have eff : BodyHistory.Pass.Effect true y z := (((BodyHistory.Pass.step d).callArgsAt _ _ _ _).run argsChecked).trans
    ((BodyHistory.Pass.Safe.noteRes _ _).run write)
  exact frame.restore ⟨(note.1.trans lex.1).symm,eff.cur.symm,(note.2.trans lex.2).symm,
    eff.record.symm,eff.staticOnly.symm⟩

/-- Retain the original let and the probe input. A nested expression
proof can recover its committed occurrence from this witness. -/
inductive Source (rs : RequestRoots st) (Γ : TyEnv) (c : Cx) (j : Nat) :
    Nat → St → SExpr → ActionCall → Option SExpr → List Arg → Prop where
  | bound {d b p ann e s xs tail w t z call recv args : _}
      (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail (j+2) Γ c)
      (plain : ¬ Draw p e) (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,t))
      (probe : (Check.actionCallAt d e).run t = .ok (some call,z))
      (called : calledAction c e = some (call.key,recv,args)) :
      Source rs Γ c j d t e call recv args

structure Inputs (rs : RequestRoots st) (Γ : TyEnv) (c : Cx) (j d : Nat) (b : St)
    (e : SExpr) (call : ActionCall) (recv : Option SExpr) (args : List Arg)
    (f : FnItem) (home : Nat) (a : ScanCx) (first last : St) : Prop where
  source : Source rs Γ c j d b e call recv args
  frame : Frame b Γ c
  setup : Calls.Setup (d-1) b e call.key first
  before : Frame first Γ c
  sequence : Sequence (d-2) first (args.zip (params call recv)) last
  context : a.toCx = scanCx c
  scans : Visits a j call recv args f home
  receiver : ∀ x, recv = some x → ∃ v u τ,
    (Check.exprAt (d-1) x none).run b = .ok (v,u) ∧ call.params.head? = some v.ty ∧
    Front.lay c.st Front.layDepth v.ty = some τ
  item : c.st.fnDefs.get? call.key = some (f,home)
  form : recv.isSome = f.selfParam.isSome
  arity : args.length = f.params.length
  length : args.length = (params call recv).length
  room : args.length+1 < j

theorem inputs (selected : BodyLimits.roots st = .ok rs)
    (source : Source rs Γ c j d b e call recv args)
    (seen : InlineScan c j call recv args)
    (item : c.st.fnDefs.get? call.key = some (f,home)) :
    ∃ a first last, Inputs rs Γ c j d b e call recv args f home a first last := by
  cases source with
  | bound here plain read probe called =>
    have src := Source.bound here plain read probe called
    have test : Probe _ _ _ _ _ (some call) _ := ⟨_,read,probe⟩
    obtain ⟨_,_,sig,_⟩ := here.positive selected plain test
    have checks := seen.checks item sig
    have arity := (here.boundArity selected plain test called item).2
    obtain ⟨a,ctx,scan⟩ := visits seen item sig
    obtain ⟨_,r,as,first,last,site,setup,_,_,_,note,receiver,_,_,checked⟩ := Calls.probeTrace probe
    obtain ⟨hr,hs⟩ := site.actuals called
    subst r as
    have frame := here.frame.restore (annotationPreserves read)
    have before := preFrame (frame.restore (BodyExpr.probePreserves probe)) note checked
    refine ⟨a,first,last,src,frame,setup,before,sequence checked,ctx,scan,?_,item,checks.receiver,
      arity,Calls.argumentCount checked,seen.room item sig⟩
    intro x eq
    obtain ⟨v,u,run,head⟩ := receiver x eq
    have mem : v.ty ∈ call.params := by
      cases h : call.params <;> simp [h] at head ⊢
      exact .inl head.symm
    obtain ⟨τ,layout⟩ := checks.layouts v.ty (.tail _ mem)
    exact ⟨v,u,τ,run,head,layout⟩

end Invoke
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
