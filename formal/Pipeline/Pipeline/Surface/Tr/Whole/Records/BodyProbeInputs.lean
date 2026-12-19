import Pipeline.Surface.Tr.Whole.Records.BodyActionPredicate

/-! F0019, #440. Recover receiver and argument visits of successful
action probes. The outer call does not write a value type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots Operand Arguments
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

namespace ActionPredicate
variable {c : ScanCx} {d : Nat} {s sp : Span} {args : List Arg}
  {b a u z : St} {p : _root_.Surface.Path} {e : Expr} {id : Option Ident}

private theorem checkedArgs {vs ps label loc r} {kind : Arguments.Call}
    (pre : FrameAt loc a b) (setup : Setup kind a b)
    (valid : Index.State (Index.extent b) b)
    (types : Index.Good (Index.extent b) ps)
    (run : (Check.callArgsAt d args ps label s).run b = .ok (vs,u))
    (note : (Check.noteRes loc r).run u = .ok ((),z)) : Schedule kind loc args a z := by
  have ord := order run valid types
  refine ⟨_,_,pre,valid,ord,
    finishAt (frameAt (Pass.Safe.noteRes _ _) (fun clear => Slots.Safe.noteRes _ _ clear) note)
      (ord.indices valid) note ?_,setup,Early.Safe.noteRes (r := u) _ _ rfl note⟩
  checker_index


private theorem back {loc} (pre : FrameAt loc b a) (steps : TraceAt loc args a z) :
    TraceAt loc args b z := by
  obtain ⟨_,_,start,rest⟩ := steps
  exact ⟨_,_,pre.trans start,rest⟩

/-- A direct action lookup qualifies a name but never resolves a
constructor. A miss leaves the type table unchanged. -/
theorem directSchedule {call}
    (run : (Check.actionCallAt (d+1) (.mk (.call (.mk (.path p) sp) args) s)).run b = .ok (call,z))
    (initial : Index.State (Index.extent b) b) :
    (call = none ∧ z.tyAt = b.tyAt) ∨
      (call.isSome = true ∧ Schedule .direct p.span args b z) := by
  rw [Check.actionCallAt.eq_def] at run
  dsimp only [Expr.k,Expr.sp] at run
  obtain ⟨_,_,lookup,rest⟩ := bindRun run
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  have same := Early.Safe.qualify (r := b) _ rfl lookup
  split at rest
  case h_2 => cases rest; exact .inl ⟨rfl,same⟩
  obtain ⟨_,_,inputs,post⟩ := bindRun rest
  obtain ⟨_,_,note,ret⟩ := bindRun post
  cases ret
  have valid := ((Index.Safe.qualify p) (Index.Extent.refl _) initial lookup).2.1
  exact .inr ⟨rfl,checkedArgs (frameAt (Pass.Safe.qualify _) (fun _ => Slots.Safe.qualify _) lookup)
    (.quiet same) valid (by checker_index) inputs note⟩

theorem directTrace {call}
    (run : (Check.actionCallAt d (.mk (.call (.mk (.path p) sp) args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b) : TraceAt p.span args b z := by
  cases d with
  | zero => rw [Check.actionCallAt] at run; contradiction
  | succ d =>
    rcases directSchedule run initial with ⟨bad,_⟩ | ⟨_,schedule⟩
    · contradiction
    exact schedule.trace

theorem direct {call}
    (run : (Check.actionCallAt d (.mk (.call (.mk (.path p) sp) args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b)
    (hit : Arg.mk id e ∈ args) :
    Conditions.Entered b z (.expr (.mk (.call (.mk (.path p) sp) args) s)) e := by
  refine Arguments.entered (head := fun m => walk m (.expr (.mk (.path p) sp)))
    ?_ (fun _ => growsVisit) (.refl _) (fun _ h => h) (directTrace run initial).types hit
  intro m
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  rw [← walks]
  rfl

/-- A failed generic action lookup may check both the type arguments
and an implementation signature. Its value argument list is empty. -/
theorem specializedSchedule {ts mem call}
    (run : (Check.actionCallAt (d+1) (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)).run b =
      .ok (call,z)) (initial : Index.State (Index.extent b) b) :
    (call = none ∧ z.tyAt = b.tyAt) ∨
      GenericSchedule d p ts sp (if call.isSome then args else []) b z := by
  rw [Check.actionCallAt.eq_def] at run
  dsimp only [Expr.k,Expr.sp] at run
  obtain ⟨key,h,lookup,rest⟩ := bindRun run
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  split at rest
  case isFalse =>
    cases rest
    exact .inl ⟨rfl,Early.Safe.qualify (r := b) _ rfl lookup⟩
  obtain ⟨ty,a,inst,rest⟩ := bindRun rest
  have valid := ((Index.Safe.qualify p) (Index.Extent.refl _) initial lookup).2.1
  obtain ⟨_,ready,good⟩ := (Index.step d).instGenericAt _ _ _ (Index.Extent.refl _) valid inst
  refine .inr ⟨a,⟨key,h,ty,lookup,inst⟩,?_⟩
  split at rest
  case h_2 =>
    cases rest
    exact ⟨_,_,.refl _,ready,.nil,.here ready,.quiet rfl,rfl⟩
  obtain ⟨⟨⟩,j,ensure,rest⟩ := bindRun rest
  obtain ⟨_,k,row,rest⟩ := bindRun rest
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  have ok := ((Index.step d).ensureMonoAt _ (by checker_index) (Index.Extent.refl _) ready ensure).2.1
  have next := (Index.Safe.defOf _ (Index.Extent.refl _) ok row).2.1
  have pre := frameAt (loc := p.span) ((Pass.step d).ensureMonoAt _)
    (fun _ => (Slots.step d).ensureMonoAt _) ensure
  have before := pre.trans (frameAt (Pass.Safe.defOf _) (fun _ => Slots.Safe.defOf _) row)
  have setup : Setup (.generic d) a k :=
    .seq (.ensure (.inr rfl) (by checker_index) ensure) pre.progress ok
      (.quiet (Early.Safe.defOf (r := j) _ rfl row))
  split at rest
  case h_2 =>
    cases rest
    exact ⟨_,_,before,next,.nil,.here next,setup,rfl⟩
  obtain ⟨_,_,inputs,post⟩ := bindRun rest
  obtain ⟨_,_,note,ret⟩ := bindRun post
  cases ret
  exact checkedArgs before setup next (by checker_index) inputs note

theorem specializedTrace {ts mem call}
    (run : (Check.actionCallAt d (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b) : PreparedAt p.span ts args b z := by
  cases d with
  | zero => rw [Check.actionCallAt] at run; contradiction
  | succ d =>
    rcases specializedSchedule run initial with ⟨bad,_⟩ | schedule
    · contradiction
    exact schedule.prepared initial

theorem specialized {ts mem call}
    (run : (Check.actionCallAt d (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b)
    (hit : Arg.mk id e ∈ args) :
    Conditions.Entered b z (.expr (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)) e := by
  obtain ⟨_,pre,keep,trace⟩ := specializedTrace run initial
  refine Arguments.entered (head := fun m => walk m (.expr (.mk (.genericPath p ts (some mem)) sp)))
    ?_ (fun _ => growsVisit) pre (fun away => keep away.expr.ofExpr.2) trace.types hit
  intro m
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  rw [← walks]
  rfl

variable {x : Expr} {f : Ident}

/-- Both outcomes visit the receiver and look up its owner. An
implementation can be registered even if no action is selected.
Only a positive probe checks arguments and records a resolution. -/
theorem methodSchedule {call}
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (call,z)) :
    ∃ r a dn h, (Check.exprAt d x none).run b = .ok (r,a) ∧
      (Check.defKey?At d r.ty).run a = .ok (dn,h) ∧
      ((dn = none ∧ call = none ∧ z = h) ∨
        ∃ owner j key k, dn = some owner ∧
          (j = h ∨ ∃ id, r.ty = .def_ id ∧ (Check.ensureMonoAt d id).run h = .ok ((),j)) ∧
          (Check.methodKey owner f.text r).run j = .ok (key,k) ∧
          ((call = none ∧ z = k) ∨ ∃ ps ret vs m,
            call = some ⟨key,ps,ret⟩ ∧ k.callables.get? key = some (.action ps ret) ∧
            (Check.callArgsAt d args ps.tail key s).run k = .ok (vs,m) ∧
            (Check.noteRes f.span (.fn key)).run m = .ok ((),z))) := by
  rw [Check.actionCallAt.eq_def] at run
  dsimp only [Expr.k,Expr.sp] at run
  obtain ⟨r,a,recv,run⟩ := bindRun run
  obtain ⟨dn,h,defn,run⟩ := bindRun run
  refine ⟨r,a,dn,h,recv,defn,?_⟩
  cases dn with
  | none => cases run; exact .inl ⟨rfl,rfl,rfl⟩
  | some owner =>
    dsimp only at run
    split at run
    case' h_1 =>
      rename_i id shape
      obtain ⟨⟨⟩,j,ensure,run⟩ := bindRun run
      obtain ⟨key,k,lookup,run⟩ := bindRun run
      refine .inr ⟨owner,j,key,k,rfl,.inr ⟨id,shape,ensure⟩,lookup,?_⟩
    case' h_2 =>
      obtain ⟨key,k,lookup,run⟩ := bindRun run
      refine .inr ⟨owner,h,key,k,rfl,.inl rfl,lookup,?_⟩
    all_goals
      obtain ⟨_,_,read,run⟩ := bindRun run
      cases read
      split at run <;> try solve | cases run; exact .inl ⟨rfl,rfl⟩
      rename_i ps ret found
      split at run
      · obtain ⟨_,_,bad,_⟩ := bindRun run
        cases bad
      obtain ⟨vs,m,inputs,run⟩ := bindRun run
      obtain ⟨⟨⟩,_,note,done⟩ := bindRun run
      cases done
      exact .inr ⟨ps,ret,vs,m,rfl,found,inputs,note⟩

/-- The setup interval preserves all protected slots. Independently,
a valid receiver bounds the owner index before any implementation
is checked and the argument environment afterwards. -/
theorem methodSetup {r : V} {h j k : St} {owner key}
    (defn : (Check.defKey?At d r.ty).run a = .ok (some owner,h))
    (init : j = h ∨ ∃ id, r.ty = .def_ id ∧ (Check.ensureMonoAt d id).run h = .ok ((),j))
    (lookup : (Check.methodKey owner f.text r).run j = .ok (key,k)) :
    FrameAt f.span a k ∧
      (Index.State (Index.extent a) a → Index.Good (Index.extent a) r →
        Index.State (Index.extent h) h ∧ Index.Good (Index.extent h) r.ty ∧
        Index.State (Index.extent k) k) := by
  constructor
  · have pre := frameAt (loc := f.span) ((Pass.step d).defKey?At _)
      (fun _ => (Slots.step d).defKey?At _) defn
    have setup : FrameAt f.span h j := by
      rcases init with rfl | ⟨_,_,ensure⟩
      · exact .refl _
      exact frameAt ((Pass.step d).ensureMonoAt _) (fun _ => (Slots.step d).ensureMonoAt _) ensure
    exact (pre.trans setup).trans (frameAt (Pass.Safe.methodKey _ _ _)
      (fun _ => Slots.Safe.methodKey _ _ _) lookup)
  intro ready typed
  obtain ⟨le,good,_⟩ := (Index.step d).defKey?At _ (Index.Good.val typed)
    (Index.Extent.refl _) ready defn
  have ty := Index.Bound.more le (Index.Good.val typed)
  refine ⟨good,ty,?_⟩
  have next : Index.State (Index.extent j) j := by
    rcases init with rfl | ⟨id,shape,ensure⟩
    · exact good
    rw [shape] at ty
    exact ((Index.step d).ensureMonoAt _ ty (Index.Extent.refl _) good ensure).2.1
  exact (Index.Safe.methodKey _ _ _ (Index.Extent.refl _) next lookup).2.1

theorem negativeReceiverAt
    (probe : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (none,a)) :
    ∃ v u, (Check.exprAt d x none).run b = .ok (v,u) ∧ Arguments.Frame u a := by
  obtain ⟨r,u,dn,h,recv,defn,rest⟩ := methodSchedule probe
  refine ⟨r,u,recv,?_⟩
  rcases rest with ⟨_,_,rfl⟩ | ⟨_,j,_,_,rfl,init,lookup,tail⟩
  · exact Arguments.frame ((Pass.step d).defKey?At _)
      (fun {_} => (Slots.step d).defKey?At _) defn
  rcases tail with ⟨_,rfl⟩ | ⟨_,_,_,_,bad,_⟩
  · exact (methodSetup (f := f) defn init lookup).1.types
  contradiction

theorem methodTrace {call}
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (some call,z))
    (valid : Index.State (Index.extent b) b) :
    ∃ a v, (Check.exprAt d x none).run b = .ok (v,a) ∧ TraceAt f.span args a z := by
  obtain ⟨r,a,_,h,recv,defn,⟨_,bad,_⟩ | ⟨owner,j,key,k,rfl,init,lookup,tail⟩⟩ :=
    methodSchedule run
  · contradiction
  rcases tail with ⟨bad,_⟩ | ⟨_,_,_,_,_,found,inputs,note⟩
  · contradiction
  obtain ⟨_,ready,typed⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid recv
  obtain ⟨before,carry⟩ := methodSetup (f := f) defn init lookup
  have ok := (carry ready typed).2.2
  exact ⟨_,_,recv,back before
    (checkedArgs (kind := .method d) (.refl _) (.quiet rfl) ok (by checker_index) inputs note).trace⟩

theorem method {call}
    (run : (Check.actionCallAt d (.mk (.method x f args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b) :
    Conditions.Entered b z (.expr (.mk (.method x f args) s)) x ∧
      ∀ {id e}, Arg.mk id e ∈ args → Conditions.Entered b z (.expr (.mk (.method x f args) s)) e := by
  cases d with
  | zero => rw [Check.actionCallAt] at run; contradiction
  | succ d =>
    obtain ⟨_,_,recv,trace⟩ := methodTrace run initial
    replace trace := trace.types
    refine ⟨?_,fun hit => Arguments.methodInput recv trace hit⟩
    obtain ⟨_,_,start,_,order,finish⟩ := trace
    refine ⟨_,_,_,_,_,MethodVisit.receiverWindow initial
      (start.progress.trans (order.progress.trans finish.progress)).during ?_,recv,Index.Good.none⟩
    intro k clean h
    refine finish.safe (order.safe ?_ (start.safe h))
    intro y mem
    obtain ⟨⟨_,_⟩,hit,rfl⟩ := List.mem_map.mp mem
    exact clean _ hit

open BodyLimits.Failure (CallForm boundKey callScope)

theorem Probe.inputs {pos recv call}
    (run : (Check.actionCallAt d x).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b) (form : CallForm x pos recv args) :
    (∀ {a}, recv = some a → Conditions.Entered b z (.expr x) a) ∧
      (∀ {id e}, Arg.mk id e ∈ args → Conditions.Entered b z (.expr x) e) := by
  obtain ⟨_,_,_,_,_,site,_⟩ := BodyStmt.Calls.probeWrite run
  cases site <;> cases form
  · obtain ⟨rec,all⟩ := method run initial
    exact ⟨fun eq => by cases eq; exact rec,all⟩
  · exact ⟨fun eq => by contradiction,fun hit => direct run initial hit⟩
  exact ⟨fun eq => by contradiction,fun hit => specialized run initial hit⟩

variable {k n j : Nat} {leaf child : Child} {err : BodyLimits.Problem}

/-- A dispatched action visits the receiver and actuals in caller
scope. Its block must use the declaration selected in the final table. -/
theorem followInputs {P : Expr → Prop}
    (inputs : ∀ {pos recv args}, CallForm x pos recv args →
      (∀ {a}, recv = some a → P a) ∧ (∀ {id e}, Arg.mk id e ∈ args → P e))
    (edge : DispatchChild c n x child)
    (rest : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    ((boundKey c x = none ∧ ∀ s, ¬ BodyLimits.Failure.Collision c x s) ∧
      ChildPath k (.job c n (.value x)) j leaf) ∨
    (∃ e f, P e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
    (∃ a f block, Requirements.CallTarget c.st (.job a f (.block true block)) ∧
      ChildPath k (.job a f (.block true block)) j leaf) := by
  cases edge with
  | value _ miss => exact .inl ⟨miss,rest⟩
  | inline form _ item sig step =>
    obtain ⟨recv,actual⟩ := inputs form
    cases step with
    | receiver same => exact .inr (.inl ⟨_,_,recv same,rest⟩)
    | argument hit =>
      have arg := (List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit))).1
      obtain ⟨_,_,_,member,tail⟩ := (Requirements.Actual.argument arg).value rest gap
      exact .inr (.inl ⟨_,_,actual member,tail⟩)
    | body =>
      refine .inr (.inr ⟨_,_,_,?_,rest⟩)
      exact ⟨rfl,_,_,_,item,sig,rfl⟩

theorem Probe.follow (ok : Probe c x) (edge : DispatchChild c n x child)
    (rest : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    ((boundKey c x = none ∧ ∀ s, ¬ BodyLimits.Failure.Collision c x s) ∧
      ChildPath k (.job c n (.value x)) j leaf) ∨
    (∃ e f, ValueRecording c e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
    (∃ a f block, Requirements.CallTarget c.st (.job a f (.block true block)) ∧
      ChildPath k (.job a f (.block true block)) j leaf) := by
  obtain ⟨_,_,_,_,run,reg⟩ := ok
  refine followInputs ?_ edge rest gap
  intro pos recv args form
  obtain ⟨base,actual⟩ := Probe.inputs run reg.valid form
  exact ⟨fun eq => (base eq).fromBody reg,fun hit => (actual hit).fromBody reg⟩

end ActionPredicate
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
