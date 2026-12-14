import Pipeline.Surface.Tr.FragmentFuelEntry
import Pipeline.Surface.Tr.FragmentTypedAdvance

/-! # Experimental F0019 / #248, ordered Boolean writes of action guards -/

namespace Pipeline.Surface.Tr.Fragment.Guarded
open _root_.Surface _root_.Surface.Check Syntax Sequential Variant
open IntLet (inScope)

/-- Spans are in execution order. Each condition records children
before parents, and the next condition starts after the entire tree. -/
inductive Trace : List SStmt → List Span → Prop where
  | nil : Trace [] []
  | cons {c p ss xs ys} (tree : BoolNest c xs) (depth : xs.length ≤ 16)
      (rest : Trace ss ys) : Trace (.require c p :: ss) (xs.reverse ++ ys)

variable {s : Schema} {ss : List SStmt} {ps : List Span} {p sp : Span} {st : St}
  {id n : Nat} {key : String}

theorem derive {method env action want sizes t e}
    (run : scanAt 16 s method env action want sizes ss e = some t)
    (cost : Fuel.guards 3 ss = some n) : ∃ ps, Trace ss ps := by
  refine scan_induction (fun _ _ tail => ∀ m, Fuel.guards 3 tail = some m →
    ∃ ps, Trace tail ps) run ?_ ?_ n cost
  · exact fun _ _ _ _ _ _ _ => ⟨_,.nil⟩
  intro ρ zs stmt tail _ guard m more
  cases stmt <;> try contradiction
  rw [Fuel.guards] at more
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at more
  obtain ⟨a,cond,b,rest,_⟩ := more
  obtain ⟨_,_,typed,_,ih⟩ := guard _ _ rfl
  obtain ⟨_,tree,_⟩ := Fuel.nest cond
  obtain ⟨_,later⟩ := ih b rest
  exact ⟨_,.cons tree (tree.bound typed) later⟩

theorem Trace.positions (trace : Trace ss ps) (loc : Suffix p ss (.mk .selfValue sp)) :
    Inside p sp ∧ ∀ q ∈ ps, Inside p q ∧ q.hi ≤ sp.lo := by
  induction trace generalizing p with
  | nil => exact ⟨loc.nil.span,by simp⟩
  | @cons c _ _ xs ys tree _ _ ih =>
    cases c
    obtain ⟨pos,r,sub,sep,later⟩ := SuffixAt.require loc
    obtain ⟨last,rest⟩ := ih later
    refine ⟨sub.trans last,?_⟩
    intro q mem
    rcases List.mem_append.mp mem with first | next
    · have hit := tree.inside pos.tight q (List.mem_reverse.mp first)
      exact ⟨pos.span.trans hit,Nat.le_trans hit.2.2 (Nat.le_trans sep last.1)⟩
    exact ⟨sub.trans (rest q next).1,(rest q next).2⟩

theorem push (st : St) (key : String) (ps : List Span) :
    saveBools (inScope [] st) key ps = inScope [] (saveBools st key ps) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change saveBool (saveBools (inScope [] st) key ps) key a =
      inScope [] (saveBool (saveBools st key ps) key a)
    rw [ih]
    generalize saveBools st key ps = u
    cases syn : u.synthetic <;> simp only [saveBool,inScope,saveType,syn] <;>
      first | rfl | split <;> first | rfl | simp only [syn]

/-- The checker's loop does not decrease depth between statements.
Factor one visit out of the real scoped step, leaving the suffix intact. -/
theorem consume {c outer d e ty} (tree : BoolNest c ps)
    (slots : ∀ q ∈ ps, BoolSlot st key q) (room : 4 * ps.length ≤ d) :
    (stepBlockAt (d+2) (.mk (.require c p :: ss) e outer) ty).run st =
      (stepBlockAt (d+2) (.mk ss e outer) ty).run (saveBools st key ps) := by
  have visit := tree.expr_ok (st := inScope [] st) (key := key)
    (fun q m => by obtain ⟨a,b,c,x⟩ := slots q m; exact ⟨a,b,c,x⟩) room (.inr rfl)
  rw [push] at visit
  have stmt : (stepStmtAt (d+1) (.require c p)).run (inScope [] st) =
      .ok ((),inScope [] (saveBools st key ps)) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,visit]
    rfl
  unfold inScope at stmt
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  simp only [stepBlockAt,arm_scope,List.forIn_cons,StateT.run_bind,stmt,ok_bind,StateT.run_pure,
    pure_bind]

theorem Trace.strip {outer d e ty} (trace : Trace ss ps)
    (slots : ∀ q ∈ ps, BoolSlot st key q) (room : 64 ≤ d) :
    (stepBlockAt (d+2) (.mk ss e outer) ty).run st =
      (stepBlockAt (d+2) (.mk [] e outer) ty).run (saveBools st key ps.reverse) := by
  induction trace generalizing st with
  | nil => rfl
  | @cons c loc ss xs ys tree depth rest ih =>
    obtain ⟨front,back⟩ := List.forall_mem_append.mp slots
    rw [consume tree (fun q m => front q (List.mem_reverse.mpr m)) (by omega),
      ih (fun q m => (back q m).after xs)]
    simp [saveBools]

theorem frame (within : ∀ q ∈ ps, Inside p q) (st key) :
    Frame p st (saveBools st key ps) ∧
    (PlainScope st → PlainScope (saveBools st key ps)) := by
  induction ps with
  | nil => exact ⟨.refl _ _,id⟩
  | cons q qs ih =>
    obtain ⟨sub,rest⟩ := List.forall_mem_cons.mp within
    obtain ⟨keep,ok⟩ := ih rest
    change Frame p st (saveBool _ _ _) ∧ (PlainScope st → PlainScope (saveBool _ _ _))
    unfold saveBool
    split
    · exact ⟨keep,ok⟩
    refine ⟨keep.trans (type_frame _ sub _ _),?_⟩
    intro plain
    have b := ok plain
    unfold saveType
    split <;> exact ⟨b.cur,b.root,b.subs,b.structs,b.types⟩

def written (st : St) (key : String) (ps : List Span) (sp : Span) (id : Nat) :=
  saveType (saveBools st key ps.reverse) key sp (.def_ id)

theorem Trace.run {outer} (trace : Trace ss ps) (loc : Suffix p ss (.mk .selfValue sp))
    (plain : PlainScope st) (leaf : StateLeaf st id key .selfValue st)
    (fresh : ∀ q, Inside p q → FreshType st key q) :
    let t := written st key ps sp id
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st = .ok ((),t) ∧
    Frame p st t ∧ PlainScope t ∧ FreshType (saveBools st key ps.reverse) key sp := by
  obtain ⟨sub,all⟩ := trace.positions loc
  have slots : ∀ q ∈ ps, BoolSlot st key q := by
    intro q mem
    have f := fresh q (all q mem).1
    exact ⟨f.record,f.mono,f.within,.inl (by simp only [f.span,f.instanceKey,ite_self])⟩
  have guards : ∀ q ∈ ps.reverse, Inside ⟨p.lo,sp.lo⟩ q := by
    intro q mem
    obtain ⟨⟨a,b,_⟩,c⟩ := all q (List.mem_reverse.mp mem)
    exact ⟨a,b,c⟩
  obtain ⟨f,ok⟩ := frame guards st key
  have keep := (frame (p := p) (ps := ps.reverse)
    (fun q mem => (all q (List.mem_reverse.mp mem)).1) st key).1
  have b := ok plain
  have same := f.outside sp (fun i => (Nat.not_le_of_gt sub.2.1) i.2.2)
  have prev := fresh sp sub
  have last : FreshType (saveBools st key ps.reverse) key sp := by
    refine ⟨f.record.trans prev.record,f.inMono.trans prev.mono,f.withinKey.trans prev.within,?_,?_⟩
    · rw [b.cur,same.ty,← plain.cur,prev.span]
    · rw [b.cur,same.monoTy,← plain.cur,prev.instanceKey]
  refine ⟨?_,keep.trans (type_frame _ sub _ _),?_,last⟩
  · unfold Check.stepBlock
    rw [show checkDepth = 99998 + 2 from rfl,trace.strip slots (by decide)]
    apply step_block_state_ok 99994 _ _ last
    cases leaf with
    | self has ty => exact .self (by rw [f.body,has]) (by rw [f.body,ty])
  · unfold written saveType
    split <;> exact ⟨b.cur,b.root,b.subs,b.structs,b.types⟩

end Pipeline.Surface.Tr.Fragment.Guarded
