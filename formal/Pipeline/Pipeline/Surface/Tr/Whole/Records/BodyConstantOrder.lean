import Pipeline.Surface.Tr.Whole.Records.BodyConstantSlot

/-! F0019, #440. Pull the selected constant key list back through
the completed jobs, both queue drains and the model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x : Expr}
  {sp : Span} {rs : BodyLimits.RequestRoots st}

private theorem queueOrder {n : Nat} {s t : St} {xs}
    (run : (queue n).run s = .ok (xs,t)) (all : ∀ v ∈ xs, Completed v) :
    t.constOrder = s.constOrder := by
  refine (drain (xs := []) (P := fun z _ => z.constOrder = s.constOrder)
    (Q := Completed) ?_ run rfl all).2
  intro b prev mb ms z _ prior done
  have e : Pass.Progress true {b with pending := ms} z :=
    (Pass.Safe.job (.instanceOf mb)).progress done
  exact (congrArg Prod.snd e.plan).trans prior

theorem Visit.orderEq (v : Visit st p.declared k row x) :
    st.constOrder = v.left ++ k :: v.right := by
  have all := w.completed
  rw [p.visits] at all
  obtain ⟨early,late⟩ := List.forall_mem_append.mp all
  have first := queueOrder p.first (List.forall_mem_append.mp early).2
  have last := queueOrder p.second late
  have middle : Pass.Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  have finish : Pass.Progress true p.drained w.final :=
    (show Pass.Safe Check.markRecursion by unfold Check.markRecursion; checker_effect).progress p.finish
  have value := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  have out := congrArg Check.St.constOrder w.output
  exact out.trans <| (congrArg Prod.snd finish.plan).trans <| last.trans <|
    (congrArg Prod.snd middle.plan).trans <| first.trans <|
    (congrArg Prod.snd (Pass.direct p.calls).effect.plan).trans <|
    (congrArg Prod.snd (v.suffixChecks.progress valueSafe).plan).trans <|
    (congrArg Prod.snd value.plan).trans <|
    (congrArg Prod.snd (v.prefixChecks.progress valueSafe).plan).trans <|
    (congrArg Prod.snd (v.types.progress typeSafe).plan).trans v.order

theorem Visit.once (v : Visit st p.declared k row x) (selected : BodyLimits.roots st = .ok rs) :
    k ∉ v.left ∧ k ∉ v.right := by
  have keys := (Pass.uniqueWithConstants (BodyLimits.roots_distinctDeclarations selected)).1
  rw [v.orderEq,List.nodup_append,List.nodup_cons] at keys
  exact ⟨fun hit => keys.2.2 _ hit _ (.head _) rfl,keys.2.1.1⟩

theorem Visit.outside (v : Visit st p.declared k row x)
    (selected : BodyLimits.roots st = .ok rs)
    (key : ∀ name other, st.consts.get? name = some other →
      other.valueUnit = row.valueUnit → other.value = some x → name = k) :
    OutsideValues st row.valueUnit x v.left ∧ OutsideValues st row.valueUnit x v.right := by
  obtain ⟨left,right⟩ := v.once selected
  constructor
  · intro name mem other found unit same
    exact left (key name other found unit same ▸ mem)
  · intro name mem other found unit same
    exact right (key name other found unit same ▸ mem)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
