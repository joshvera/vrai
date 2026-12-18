import Pipeline.Surface.Tr.Whole.Records.BodyStepLetSlot
import Pipeline.Surface.Tr.Whole.Records.BodyLogicalSlots

/-! F0019, #440. A draw checks the domain directly. Its enclosing
one_of call has no value recording of its own. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem roots)
open BodyLimits.Failure (draw? Maps)

namespace StatementSlot
variable {d : Nat} {c : ScanCx} {e dom keys vals : Expr} {p : Pattern}
  {ann : Option TypeExpr} {sp : Span} {b t : St}

private theorem shapeOfDraw (hit : draw? e = some dom) :
    ∃ path fn name s, e = .mk (.call (.mk (.path path) fn) [.mk name dom]) s ∧
      Check.pathText path = "one_of" := by
  obtain ⟨kind,s⟩ := e
  unfold draw? at hit
  dsimp only [Expr.k] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i one
  cases hit
  exact ⟨_,_,_,_,rfl,eq_of_beq one⟩

private theorem drawVisit (hit : draw? e = some dom)
    (actual : (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),t)) :
    ∃ w a v z ws, (ann.mapM (Check.tyAt d)).run b = .ok (w,a) ∧
      (Check.exprAt d dom (w.map Check.Ty.set)).run a = .ok (v,z) ∧
      t = List.foldl BodyBindings.push z ws := by
  obtain ⟨path,fn,name,s,rfl,one⟩ := shapeOfDraw hit
  rw [Check.stepStmtAt] at actual
  obtain ⟨w,a,read,next⟩ := bindRun actual
  simp only [Expr.k,one,beq_self_eq_true,↓reduceIte] at next
  obtain ⟨_,_,check,set⟩ := bindRun next
  cases name with
  | some _ => contradiction
  | none =>
    cases check
    obtain ⟨v,z,expr,last⟩ := bindRun set
    split at last
    · rename_i ty _
      split at last
      · rename_i id _
        refine ⟨_,_,_,_,[⟨.source (Check.pathText id),ty,.none⟩],read,expr,?_⟩
        cases last
        rfl
      · contradiction
    · obtain ⟨_,_,_,bad⟩ := bindRun last
      contradiction

theorem Checked.draw (checked : Checked c true (.let_ p ann e sp))
    (hit : draw? e = some dom) : ValueRecording c dom := by
  obtain ⟨depth,b,t,_,actual,valid,home,later,_,keep⟩ := checked.head
  obtain ⟨w,a,v,z,ws,read,expr,rfl⟩ := drawVisit (d := depth) hit actual
  obtain ⟨before,dest⟩ := inputStart valid read
  have reg : Operand.Region c a z e true := by
    refine ⟨checked.registry,checked.ready,before,(BodyBindings.annotationPass read).cur.trans home,
      (writesDuring _ _).trans later,?_⟩
    intro y u site _
    exact keep (Inside.input site actual read (afterWrites _)) (site.later.trans (writesDuring _ _))
  have part : Conditions.Window a z (.expr e) a z (.expr dom) := by
    obtain ⟨path,fn,name,s,rfl,_⟩ := shapeOfDraw hit
    refine Arguments.window (args := [.mk name dom]) (ls := []) (rs := [])
      (head := fun m => BodyLimits.Occurrence.visit m (.expr (.mk (.path path) fn)))
      ?_ (fun _ => growsVisit) rfl before (.refl _) (.refl _) (fun _ _ h => h) (fun _ h => h)
    intro m
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← Arguments.walks]
    rfl
  refine (part.operand reg).checked expr ?_
  cases w with
  | none => exact Index.Good.none
  | some _ => exact Index.Good.some (Index.Nominal.set (Index.Good.unsome dest))

theorem mapInputs (ok : ValueRecording c dom) (shape : Maps dom keys vals) :
    ValueRecording c keys ∧ ValueRecording c vals := by
  obtain ⟨pos,path,fn,a,b,s,rfl⟩ := shape
  have plain : Check.pathText ⟨[⟨"maps",pos⟩],path⟩ ≠ "enabled" := by
    change "maps" ≠ "enabled"
    decide
  have single : Check.pathText ⟨[⟨"maps",pos⟩],path⟩ ≠ "steps_to" := by
    change "maps" ≠ "steps_to"
    decide
  exact ⟨Arguments.namedArgument ok plain single List.mem_cons_self,
    Arguments.namedArgument ok plain single (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem Checked.maps (checked : Checked c true (.let_ p ann e sp))
    (hit : draw? e = some dom) (shape : Maps dom keys vals) :
    ValueRecording c keys ∧ ValueRecording c vals :=
  mapInputs (checked.draw hit) shape

theorem picked {i j n child leaf err} (inputs : ValueRecording c keys ∧ ValueRecording c vals)
    (pick : PickChild c n keys vals child) (path : ChildPath i child j leaf)
    (gap : Frontier err j leaf) :
    ∃ x f, ValueRecording c x ∧ ChildPath i (.job c f (.value x)) j leaf := by
  obtain ⟨key,val⟩ := inputs
  cases pick with
  | keys => exact ⟨_,_,key,path⟩
  | vals => exact ⟨_,_,val,path⟩
  | last =>
    obtain ⟨_,more⟩ := Operand.expected path gap
    exact ⟨_,_,val,more⟩

theorem Checked.pick {i j n child leaf err} (checked : Checked c true (.let_ p ann e sp))
    (hit : draw? e = some dom) (shape : Maps dom keys vals)
    (pick : PickChild c n keys vals child) (path : ChildPath i child j leaf)
    (gap : Frontier err j leaf) :
    ∃ x f, ValueRecording c x ∧ ChildPath i (.job c f (.value x)) j leaf :=
  picked (checked.maps hit shape) pick path gap

end StatementSlot
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
