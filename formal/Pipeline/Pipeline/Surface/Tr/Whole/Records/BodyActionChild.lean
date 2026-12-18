import Pipeline.Surface.Tr.Whole.Records.BodyActionFailure

/-! F0019, #440. A recursive call failure must come from the receiver,
an indexed actual in caller scope, or the callee block in its own scope.
The same child must succeed under every successful parent scan. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Job Problem Result splitRun)
open BodyLimits.Failure (visit CallForm Collision boundKey inlineCall inlineAction actionArgs actionBody
  destination callScope)

variable {c : ScanCx} {e : Expr} {pos : Span} {recv : Option Expr} {args : List Arg}
  {key : String} {f : FnItem} {u n d : Nat} {ps : List Check.Ty} {t : Check.Ty}
  {p : Problem}

inductive Child where
  | job (ctx : ScanCx) (fuel : Nat) (what : Job)
  | expected (ctx : ScanCx) (fuel : Nat) (expr : Expr)
  | argument (ctx : ScanCx) (fuel : Nat) (ty : Check.Ty) (expr : Expr)

def Child.run (d : Nat) : Child → Result
  | .job c n j => visit d c n j
  | .expected c n x => BodyLimits.Failure.expected d c n x
  | .argument c n t x => destination d c n t x

inductive InlineChild (a : ScanCx) (fuel : Nat) (k : String) (fn : FnItem)
    (home : Nat) (self : Option Expr) (actual : List Arg) (params : List Check.Ty) :
    Child → Prop where
  | receiver (has : self = some x) :
      InlineChild a fuel k fn home self actual params (.job a (fuel-1) (.value x))
  | argument (arg : ((Arg.mk name x,ty),i) ∈ actionArgs fn actual params) :
      InlineChild a fuel k fn home self actual params (.argument a (fuel-2-i) ty x)
  | body : InlineChild a fuel k fn home self actual params
      (.job (callScope a k fn home) (fuel-2-actual.length) (.block true fn.body))

private def actualAt (c : ScanCx) (n : Nat) : (Arg × Check.Ty) × Nat → Child
  | ((.mk _ x,ty),i) => .argument c (n-2-i) ty x

private theorem bodyRun :
    actionBody d c n key f u args ps = (do
      for arg in actionArgs f args ps do (actualAt c n arg).run d
      visit d (callScope c key f u) (n-2-args.length) (.block true f.body)) := by
  unfold actionBody
  congr 2
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩ _
  rfl

theorem InlineRest.child (more : InlineRest d c n key f u recv args ps p) :
    ∃ child, InlineChild c n key f u recv args ps child ∧ child.run d = .error p := by
  cases more with
  | receiver has bad => exact ⟨_,.receiver has,bad⟩
  | body bad =>
    rw [bodyRun] at bad
    rcases failedBind bad with loop | ⟨_,_,block⟩
    · obtain ⟨⟨⟨⟨name,x⟩,ty⟩,i⟩,mem,fail⟩ := failedEach loop
      exact ⟨_,.argument mem,fail⟩
    exact ⟨_,.body,block⟩

theorem InlineChild.passes {child : Child} (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (.action ps t))
    (source : InlineChild c n key f u recv args ps child)
    (ok : inlineCall d c n pos key recv args = .ok ()) : child.run d = .ok () := by
  rw [inlineAction item sig] at ok
  obtain ⟨_,_,rest⟩ := splitRun ok
  dsimp only at rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  obtain ⟨_,_,rest⟩ := splitRun rest
  have last : actionBody d c n key f u args ps = .ok () := by
    split at rest
    · obtain ⟨_,_,done⟩ := splitRun rest
      split at done <;> first | contradiction | assumption
    split at rest <;> first | contradiction | assumption
  rw [bodyRun] at last
  obtain ⟨_,loop,block⟩ := splitRun last
  cases source with
  | receiver has =>
    rw [has] at rest
    exact (splitRun rest).choose_spec.1
  | argument mem => exact BodyLimits.eachScan loop _ mem
  | body => exact block

inductive DispatchChild (a : ScanCx) (fuel : Nat) (x : Expr) : Child → Prop where
  | value (form : CallForm x loc self actual)
      (miss : boundKey a x = none ∧ ∀ s, ¬ Collision a x s) :
      DispatchChild a fuel x (.job a fuel (.value x))
  | inline (form : CallForm x loc self actual)
      (hit : boundKey a x = some k ∧ ∀ s, ¬ Collision a x s)
      (item : a.st.fnDefs.get? k = some (fn,home))
      (sig : a.st.callables.get? k = some (.action params result))
      (source : InlineChild a fuel k fn home self actual params next) :
      DispatchChild a fuel x next

theorem DispatchRest.child (form : CallForm e pos recv args) (more : DispatchRest d c n e p) :
    ∃ child, DispatchChild c n e child ∧ child.run d = .error p := by
  cases more with
  | value miss bad => exact ⟨_,.value form miss,bad⟩
  | inline site hit item sig rest =>
    obtain ⟨_,edge,bad⟩ := rest.child
    exact ⟨_,.inline site hit item sig edge,bad⟩

theorem DispatchChild.passes {child : Child} (edge : DispatchChild c n e child)
    (ok : visit (d+1) c (n+1) (.action e) = .ok ()) : child.run d = .ok () := by
  cases edge with
  | value form miss =>
    rcases form.dispatch (d := d) (n := n) (c := c) with ⟨_,run⟩ | ⟨_,_,_,run⟩
    · rw [run,miss.1] at ok
      exact ok
    rw [run] at ok; contradiction
  | inline form hit item sig source =>
    rcases form.dispatch (d := d) (n := n) (c := c) with ⟨_,run⟩ | ⟨_,_,_,run⟩
    · rw [run,hit.1] at ok
      exact source.passes item sig ok
    rw [run] at ok; contradiction

def Child.state : Child → Check.St
  | .job a _ _ | .expected a _ _ | .argument a _ _ _ => a.st

theorem DispatchChild.state {child : Child} (edge : DispatchChild c n e child) :
    child.state = c.st := by
  cases edge with
  | value => rfl
  | inline _ _ _ _ source => cases source <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
