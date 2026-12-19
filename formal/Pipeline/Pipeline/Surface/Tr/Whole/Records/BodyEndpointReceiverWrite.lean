import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRecordWrite

/-! F0019, #440. A stored field and a derived getter have the same
type writer. A method can check an implementation and its arguments
after the receiver, so preserve the state between these checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V M)
open BodyHistory.Index (extent)
open BodyExpr.Lexical (Keeps)

variable {b a z : St} {u d : Nat} {s t : Span} {x : Expr} {f : Ident}
  {w : Option Check.Ty} {v : V} {args : List Arg}

section
variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.derivedField owner name : Tracks (Check.derivedField owner name) := by
  unfold Check.derivedField; early_type_effect

end

private theorem afterReceiver {next : V → M V} {r}
    (run : (Check.exprAt d x none >>= next).run b = .ok (v,z))
    (recv : (Check.exprAt d x none).run b = .ok (r,a))
    (keep : Keeps (fun st => entries st = entries a) (next r)) : z.tyAt = a.tyAt := by
  rw [StateT.run_bind,recv,okBind] at run
  exact keep rfl run

/-- A derived-field resolution at the identifier cannot be the
first type stamp, even if the two spans agree. -/
theorem Written.fieldInput (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+1) (.mk (.field x f) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.field x f) s) x := by
  obtain ⟨r,a,recv,later,safe⟩ := FieldVisit.checkAt body
  have part := NamedDispatch.NameSlice.field (s := s) (x := x) (f := f) valid later safe
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  have same : z.tyAt = a.tyAt := by
    refine afterReceiver body recv ?_
    early_type_effect
  obtain ⟨_,visit⟩ := ValueRun.full recv
  exact ⟨_,_,_,_,part.types,Index.Good.none,visit,hit.1,fun empty => hit.2 (by rwa [same])⟩

/-- If the receiver left the watched slot empty, retain its exact value, index
bound and argument trace. Dispatch can force implementation headers
even when the method has no arguments. -/
def AfterReceiver (u : Nat) (t : Span) (d : Nat) (b z : St)
    (x : Expr) (f : Ident) (args : List Arg) : Prop :=
  ∃ a r, (Check.exprAt d x none).run b = .ok (r,a) ∧
    Valid a ∧ Index.Good (extent a) r ∧ Pass.Progress true b a ∧
    Written u t a z ∧ Arguments.TraceAt f.span args a z

private theorem splitReceiver (hit : Written u t b z) (valid : Valid b)
    (trace : ∃ a r, (Check.exprAt d x none).run b = .ok (r,a) ∧
      Arguments.TraceAt f.span args a z) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ AfterReceiver u t d b z x f args := by
  obtain ⟨a,r,recv,tail⟩ := trace
  rcases hit.cut a with early | later
  · have part := NamedDispatch.NameSlice.receiver (s := s) (x := x) (f := f) valid tail
    obtain ⟨_,visit⟩ := ValueRun.full recv
    exact .inl ⟨_,_,_,_,part.types,Index.Good.none,visit,early⟩
  obtain ⟨_,ready,good⟩ := (Index.step d).exprAt _ _ Index.Good.none
    (Index.Extent.refl _) valid recv
  exact .inr ⟨a,r,recv,ready,good,((Pass.step d).exprAt _ _).progress recv,later,tail⟩

theorem Written.methodReceiver (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+2) (.mk (.method x f args) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ AfterReceiver u t d b z x f args := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  exact splitReceiver hit valid (Arguments.methodAt body valid)

theorem Written.actionReceiver {call} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (some call,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ AfterReceiver u t d b z x f args :=
  splitReceiver hit valid (ActionPredicate.methodTrace run valid)

/-- The first ordinary type write during lazy method registration.
Keep the real implementation entry state, after the receiver and
owner lookup, and its index bound for the declaration proof. -/
def RegistrationWrite (u : Nat) (t : Span) (d : Nat) (b : St) : Prop :=
  ∃ h j id, Pass.Progress true b h ∧ Valid h ∧ Index.Good (extent h) (Check.Ty.def_ id) ∧
    (Check.ensureMonoAt d id).run h = .ok ((),j) ∧ Written u t h j

/-- A negative probe never enters the arguments. A positive probe
can first write there, but recording its method name cannot do so. -/
theorem Written.afterActionReceiver {call r} (hit : Written u t a z) (valid : Valid b)
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (call,z))
    (recv : (Check.exprAt d x none).run b = .ok (r,a)) :
    RegistrationWrite u t d b ∨ ∃ c k m vs, call = some c ∧
      Arguments.Frame a k ∧ Valid k ∧ Index.Good (extent k) c.params.tail ∧
      (Check.callArgsAt d args c.params.tail c.key s).run k = .ok (vs,m) ∧
      Written u t k m ∧ Arguments.Frame m z := by
  obtain ⟨_,_,_,h,first,defn,rest⟩ := ActionPredicate.methodSchedule run
  rw [recv] at first
  cases first
  have same : h.tyAt = a.tyAt := Safe.defKey?At (r := a) _ _ rfl defn
  rcases rest with ⟨_,_,rfl⟩ | ⟨_,j,_,k,rfl,init,lookup,tail⟩
  · exact (hit.changed same).elim
  obtain ⟨_,ok,typed⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid recv
  obtain ⟨before,carry⟩ := ActionPredicate.methodSetup (f := f) defn init lookup
  obtain ⟨ready,ty,last⟩ := carry ok typed
  have names : k.tyAt = j.tyAt := Safe.methodKey (r := j) _ _ _ rfl lookup
  rcases hit.cut k with early | later
  · rcases init with rfl | ⟨id,shape,ensure⟩
    · exact (early.changed (names.trans same)).elim
    rw [shape] at ty
    refine .inl ⟨h,j,id,(((Pass.step d).exprAt _ _).progress recv).trans
      (((Pass.step d).defKey?At _).progress defn),ready,ty,ensure,?_,?_⟩
    · rw [same]; exact early.1
    exact fun empty => early.2 (by rwa [names])
  rcases tail with ⟨_,rfl⟩ | ⟨ps,ret,vs,m,eq,found,inputs,note⟩
  · exact (later.changed rfl).elim
  have endTypes : z.tyAt = m.tyAt := Safe.noteRes (r := m) _ _ rfl note
  have after := Arguments.frame (Pass.Safe.noteRes _ _)
    (fun {_} => Slots.Safe.noteRes _ _ trivial) note
  refine .inr ⟨_,k,m,vs,eq,before.types,last,?_,inputs,
    ⟨later.1,fun empty => later.2 (by rwa [endTypes])⟩,after⟩
  dsimp only
  checker_index

theorem Written.negativeReceiver (hit : Written u t b z) (valid : Valid b)
    (probe : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (none,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ RegistrationWrite u t d b := by
  obtain ⟨_,a,recv,frame⟩ := ActionPredicate.negativeReceiverAt probe
  rcases hit.cut a with early | late
  · have part := MethodVisit.receiverWindow (x := x) (f := f) (s := s) (args := args)
      valid frame.progress.during (fun _ => frame.safe)
    obtain ⟨_,visit⟩ := ValueRun.full recv
    exact .inl ⟨_,_,_,_,part.slice,Index.Good.none,visit,early⟩
  rcases late.afterActionReceiver valid probe recv with reg | ⟨_,_,_,_,bad,_⟩
  · exact .inr reg
  contradiction

open Operand

/-- Unlike selecting a member of the list, this locates the
particular visit where the previously empty slot became occupied. -/
theorem Written.ordered {xs} (hit : Written u t b z) (order : Order b xs z) :
    ∃ ls x rs a m n w v, xs = ls ++ x :: rs ∧ Order b ls a ∧
      (Check.exprAt n x w).run a = .ok (v,m) ∧ Index.Good (extent a) w ∧
      Written u t a m ∧ Order m rs z := by
  induction order with
  | nil => exact (hit.changed rfl).elim
  | @cons b x w d v a xs z run good rest ih =>
    rcases hit.cut a with early | late
    · exact ⟨[],x,xs,b,a,d,w,v,rfl,.nil,run,good,early,rest⟩
    obtain ⟨ls,y,rs,_,_,_,_,_,rfl,pre,check,dest,write,post⟩ := ih late
    exact ⟨x::ls,y,rs,_,_,_,_,_,rfl,.cons run good pre,check,dest,write,post⟩

open BodyHistory.Slots
local notation "walk" => BodyLimits.Occurrence.visit

theorem Written.methodArgument {r k m}
    (hit : Written u t k m) (recv : (Check.exprAt d x none).run b = .ok (r,a))
    (before : Arguments.Frame a k) (valid : Valid k)
    (order : Order k (Arguments.values args) m) (after : Arguments.Frame m z) :
    ∃ y ∈ Arguments.values args, ChildWrite u t b z (.mk (.method x f args) s) y := by
  obtain ⟨ls,y,rs,_,_,_,_,_,eq,pre,run,dest,write,post⟩ := hit.ordered order
  have first := interval recv Index.Good.none
  obtain ⟨_,visit⟩ := ValueRun.full run
  refine ⟨y,by rw [eq]; simp,_,_,_,_,?_,dest,visit,write⟩
  refine Conditions.Window.slice (Arguments.window (head := fun n => do
      walk n (.expr x)
      BodyLimits.Occurrence.add .resolution f.span)
    ?_ (fun _ => Grows.seq growsVisit growsAdd) eq (pre.indices valid)
    (first.progress.trans (before.progress.trans pre.progress))
    (post.progress.trans after.progress) ?_ ?_)
  · intro n
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [bind_assoc,← Arguments.walks]
    rfl
  · intro focus n clean left state
    exact pre.safe left (before.safe (first.safe (clean.split growsVisit growsAdd).1.expr state))
  exact fun right state => after.safe (post.safe right state)

/-- Only a selected action may supply a first write from an argument. -/
theorem Written.actionMethod {call} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (call,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ RegistrationWrite u t d b ∨
      (call.isSome = true ∧ ∃ y ∈ Arguments.values args,
        ChildWrite u t b z (.mk (.method x f args) s) y) := by
  cases call with
  | none => exact (hit.negativeReceiver valid run).imp_right Or.inl
  | some call =>
    rcases hit.actionReceiver valid run with child | ⟨_,_,recv,_,_,_,later,_⟩
    · exact .inl child
    rcases later.afterActionReceiver valid run recv with reg | ⟨_,_,_,_,_,pre,ok,good,args,write,last⟩
    · exact .inr (.inl reg)
    exact .inr (.inr ⟨rfl,write.methodArgument recv pre ok (Arguments.order args ok good) last⟩)


/-- A method on a built-in type can instantiate an implementation
during fallback search. Keep the checked receiver type at that search. -/
def FallbackWrite (u : Nat) (t : Span) (d : Nat) (b : St) : Prop :=
  ∃ h j ty name key, Pass.Progress true b h ∧ Valid h ∧ Index.Good (extent h) ty ∧
    (Check.pureMethodAt d ty name).run h = .ok (key,j) ∧ Written u t h j

/-- In a named call only a qualified constructor lookup through an
alias can enter an endpoint before the arguments. -/
def DispatchWrite (u : Nat) (t : Span) (b : St) : Arguments.Call → Prop
  | .direct => False
  | .method d => RegistrationWrite u t d b ∨ FallbackWrite u t d b
  | .named d => ∃ k, k + 2 ≤ d ∧ AliasWrite u t k b
  | .generic d => RegistrationWrite u t d b

theorem Written.dispatch {c} (hit : Written u t a z) (valid : Valid a)
    (pre : Pass.Progress true b a) (setup : Arguments.Setup c a z) :
    DispatchWrite u t b c := by
  induction setup with
  | quiet same => exact (hit.changed same).elim
  | ensure kind good run =>
    rcases kind with rfl | rfl
    · exact Or.inl ⟨_,_,_,pre,valid,good,run,hit⟩
    exact ⟨_,_,_,pre,valid,good,run,hit⟩
  | fallback good run => exact Or.inr ⟨_,_,_,_,_,pre,valid,good,run,hit⟩
  | ctor run =>
    obtain ⟨k,le,write⟩ := hit.constructorLookup valid run
    exact ⟨k,le,write.before pre⟩
  | @seq _ _ mid _ _ step ready _ left right =>
    rcases hit.cut mid with first | last
    · exact left first valid pre
    exact right last ready (pre.trans step)

/-- The checker may still add a reference or record a resolution
after the arguments. Neither can be the first ordinary type write. -/
theorem Written.arguments {c loc} (hit : Written u t a z) (valid : Valid a)
    (pre : Pass.Progress true b a) (schedule : Arguments.Schedule c loc args a z) :
    DispatchWrite u t b c ∨ ∃ k m, Arguments.Frame a k ∧ Valid k ∧
      Order k (Arguments.values args) m ∧ Written u t k m ∧ Arguments.Frame m z := by
  obtain ⟨k,m,first,ready,order,last,setup,same⟩ := schedule
  rcases hit.cut k with early | late
  · exact .inl (early.dispatch valid pre setup)
  exact .inr ⟨k,m,first.types,ready,order,⟨late.1,fun empty => late.2 (by rwa [same])⟩,last.types⟩

theorem Written.methodInputs (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+2) (.mk (.method x f args) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.method x f args) s) x ∨ RegistrationWrite u t d b ∨
      FallbackWrite u t d b ∨
      ∃ y ∈ Arguments.values args, ChildWrite u t b z (.mk (.method x f args) s) y := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  obtain ⟨a,r,recv,schedule⟩ := Arguments.methodSchedule body valid
  rcases splitReceiver (s := s) hit valid ⟨a,r,recv,schedule.trace⟩ with child |
    ⟨_,_,first,ready,_,pre,later,_⟩
  · exact .inl child
  rw [recv] at first
  cases first
  rcases later.arguments ready pre schedule with (reg | fallback) | ⟨_,_,before,ok,ord,write,after⟩
  · exact .inr (.inl reg)
  · exact .inr (.inr (.inl fallback))
  exact .inr (.inr (.inr (write.methodArgument recv before ok ord after)))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
