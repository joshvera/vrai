import Pipeline.Surface.Tr.Preservation.ScalarGraph

/-! # Experimental #249, finite constrained paths for the unary family

Replay is newest first. The same chronological destination labels drive
both step relations. The endpoint may fail to expand, but then it cannot
supply an edge, even to an independently reachable state.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open ScalarDemo (admitted)
open ScalarDemo.Export (state)
open Pipeline (Model isTraceCB succsC)
open Pipeline.Witness (clean)
open SpockIR (i64max)

/-- Use the collection and admission obligations of IRReach.step.
Every label denotes its destination, including repeated destinations. -/
def irLine (c : SpockIR.Ctx) (s : SpockIR.Val) (x : Val) (d : SpockIR.Val) : Prop :=
  (∃ xs, c.successors s = .ok xs ∧ d ∈ xs) ∧ c.inModel s d = .ok true ∧
    ∃ j : Int, x = .int j ∧ d = state j

/-- IR counterpart of SourceEnd with the actual constrained reset. -/
def IREnd (c : SpockIR.Ctx) (tr : List Val) (P : SpockIR.Val → Prop) : Prop :=
  (∃ xs, c.initStates = .ok xs ∧ state 0 ∈ xs ∧ c.stateIn (state 0) = .ok true) ∧
    ∃ ls d, tr.reverse = .int 0 :: ls ∧ Composed.Prog.Steps (irLine c) (state 0) ls d ∧ P d

variable {f : FileSites} {k : Int} {src : Source} {m : Model}

private theorem fixed (v : Valid (requestAt f k) f.exterior.selection.key src) :
    admitted src (initial src) (row "n" 0) ∧
    ∀ n, predicate src.layout src.constraint (row "n" n) = some true := by
  unfold requestAt at v
  obtain ⟨reset,_,_,preds⟩ := BlockAt.MethodSites.threshold_fixed v
  rw [reset]
  exact ⟨⟨⟨_,rfl,.head _⟩,(preds 0).1⟩,fun n => (preds n).1⟩

theorem line_iff (v : Valid (requestAt f k) f.exterior.selection.key src) (n j : Int) :
    sourceLine src (row "n" n) (.int j) (row "n" j) ↔
      irLine (Dump.Unary.run k) (state n) (.int j) (state j) := by
  rcases expansions v n with ⟨ns,rows,vals⟩ | ⟨err,_,_,fail⟩
  · have allow : (Dump.Unary.run k).inModel (state n) (state j) = .ok true := by
      rw [SpockIR.Ctx.inModel,Dump.Unary.permit]; rfl
    simp [sourceLine,admitted,irLine,rows,vals,(fixed v).2 j,allow]
    simp [row,state]
  · simp [sourceLine,admitted,irLine,err,fail]

/-- Induct over the supplied labels in order. Generalizing the
starting integer also covers suffixes away from reset. -/
theorem steps_iff (v : Valid (requestAt f k) f.exterior.selection.key src) (ls : List Val) (n : Int)
    (P : Record → Prop) (Q : SpockIR.Val → Prop)
    (related : ∀ j, P (row "n" j) ↔ Q (state j)) :
    (∃ r, Composed.Prog.Steps (sourceLine src) (row "n" n) ls r ∧ P r) ↔
      ∃ d, Composed.Prog.Steps (irLine (Dump.Unary.run k)) (state n) ls d ∧ Q d := by
  induction ls generalizing n with
  | nil =>
    constructor
    · rintro ⟨_,path,h⟩; cases path; exact ⟨_,.refl _,(related n).mp h⟩
    · rintro ⟨_,path,h⟩; cases path; exact ⟨_,.refl _,(related n).mpr h⟩
  | cons x ls ih =>
    constructor
    · rintro ⟨_,path,h⟩
      cases path with
      | step edge rest =>
        obtain ⟨j,rfl,rfl⟩ := edge.2
        obtain ⟨_,tail,hit⟩ := (ih j).mp ⟨_,rest,h⟩
        exact ⟨_,.step ((line_iff v n j).mp edge) tail,hit⟩
    · rintro ⟨_,path,h⟩
      cases path with
      | step edge rest =>
        obtain ⟨j,rfl,rfl⟩ := edge.2.2
        obtain ⟨_,tail,hit⟩ := (ih j).mpr ⟨_,rest,h⟩
        exact ⟨_,.step ((line_iff v n j).mpr edge) tail,hit⟩

theorem end_iff (v : Valid (requestAt f k) f.exterior.selection.key src) (tr : List Val)
    (P : Record → Prop) (Q : SpockIR.Val → Prop)
    (related : ∀ n, P (row "n" n) ↔ Q (state n)) :
    SourceEnd src tr P ↔ IREnd (Dump.Unary.run k) tr Q := by
  constructor
  · rintro ⟨_,ls,_,rev,path,h⟩
    obtain ⟨d,tail,hit⟩ := (steps_iff v ls 0 P Q related).mp ⟨_,path,h⟩
    exact ⟨⟨_,Dump.Unary.start k,.head _,Dump.Unary.permit _ _⟩,ls,d,rev,tail,hit⟩
  · rintro ⟨_,ls,_,rev,path,h⟩
    obtain ⟨r,tail,hit⟩ := (steps_iff v ls 0 P Q related).mpr ⟨_,path,h⟩
    exact ⟨(fixed v).1,ls,r,rev,tail,hit⟩

private def Good (m : Model) (tr : List Val) :=
  clean m tr = true ∧ isTraceCB m tr = true

private theorem push (x y : Val) (past : List Val) :
    Good m (x :: y :: past) ↔ Good m (y :: past) ∧
      (m.evA (Model.env y) m.next).2 = false ∧ x ∈ succsC m y := by
  simp only [Good,clean,List.tail_cons,List.all_cons,isTraceCB,Pipeline.memB_iff,
    Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨⟨⟨a,c⟩,d⟩,b,e⟩,fun ⟨⟨⟨a,c⟩,d⟩,b,e⟩ => ⟨⟨a,b,c⟩,d,e⟩⟩

private theorem past_good (ls : List Val) (x : Val) (past : List Val)
    (h : Good m (ls ++ x :: past)) : Good m (x :: past) := by
  induction ls generalizing x past with
  | nil => exact h
  | cons y ls ih =>
    cases ls with
    | nil => exact ((push _ _ _).mp h).1
    | cons z zs => exact ih x past ((push _ _ _).mp h).1

/-- Relate each actual constrained typed step to the source at the
current origin. The final state's error bit is deliberately untested. -/
private theorem checked_steps (v : Valid (requestAt f k) f.exterior.selection.key src)
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (keep : ∀ n j, m.inModel (.int n) (.int j) = some true)
    (P : Record → Prop) (Q : Val → Prop) (related : ∀ n, P (row "n" n) ↔ Q (.int n))
    (ls : List Val) (n : Int) (past : List Val) (ok : Good m (.int n :: past)) :
    (∃ r, Composed.Prog.Steps (sourceLine src) (row "n" n) ls r ∧ P r) ↔
      CheckedEnd m (ls.reverse ++ .int n :: past) Q := by
  induction ls generalizing n past with
  | nil =>
    constructor
    · rintro ⟨_,path,h⟩; cases path; exact ⟨ok.1,ok.2,_,rfl,(related n).mp h⟩
    · rintro ⟨_,_,_,eq,h⟩
      obtain rfl := Option.some.inj eq
      exact ⟨_,.refl _,(related n).mpr h⟩
  | cons x ls ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    obtain ⟨ns,rows,vals,err⟩ := agree n
    unfold targetEnv at vals err
    constructor
    · rintro ⟨_,path,h⟩
      cases path with
      | step edge rest =>
        obtain ⟨⟨⟨rs,done,mem⟩,_⟩,j,rfl,rfl⟩ := edge
        unfold expansion at done
        split at done
        · contradiction
        next clean =>
          rw [← Option.some.inj done,rows,List.mem_map] at mem
          obtain ⟨i,hi,eq⟩ := mem
          obtain rfl : i = j := by simpa [row] using eq
          refine (ih _ _ ((push _ _ _).mpr ⟨ok,err.symm.trans (Bool.eq_false_iff.mpr clean),?_⟩)).mp
            ⟨_,rest,h⟩
          rw [succsC,List.mem_filter,vals]
          exact ⟨List.mem_map_of_mem hi,beq_iff_eq.mpr (keep _ _)⟩
    · intro h
      have step := past_good ls.reverse x (.int n :: past) (m := m) ⟨h.1,h.2.1⟩
      obtain ⟨_,noErr,mem⟩ := (push _ _ _).mp step
      rw [succsC,List.mem_filter,vals,List.mem_map] at mem
      obtain ⟨⟨j,hj,rfl⟩,_⟩ := mem
      obtain ⟨r,tail,hit⟩ := (ih _ _ step).mpr h
      exact ⟨r,.step ⟨⟨⟨_,by simp [expansion,err,noErr,rows],List.mem_map_of_mem hj⟩,
        (fixed v).2 j⟩,j,rfl,rfl⟩ tail,hit⟩

/-- One accepted model for all supplied traces and endpoint tests.
The chronological path starts at the actual reset, including singleton
traces. Empty or malformed traces cannot produce a checked endpoint. -/
theorem finite (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      t.model.M = targetAt (-k) ∧ Pipeline.Lowering.checkLowering (Dump.Unary.run k) t.model.M = true ∧
      (∀ n, Same "n" (successors src (row "n" n)) (t.model.M.evA (targetEnv n) t.model.M.next)) ∧
      ∀ (tr : List Val) (P : Record → Prop) (Q : Val → Prop),
        (∀ n, P (row "n" n) ↔ Q (.int n)) →
        (SourceEnd src tr P ↔ CheckedEnd t.model.M tr Q) := by
  obtain ⟨t,a,model⟩ := agreement_at v
  obtain ⟨_,_,_,_,_,_,_,ok,_,_,_,agree⟩ := a.accepted
  have pass := Dump.Unary.compared (operand_bounds v).2.1
  refine ⟨t,ok,a.label,model,model.symm ▸ pass,agree,?_⟩
  intro tr P Q related
  have lift := checked_steps v agree (fun _ _ => by rw [model]; rfl) P Q related
  have zero : Good t.model.M [.int 0] := by rw [model]; exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨_,ls,r,rev,path,h⟩
    rw [← List.reverse_reverse tr,rev,List.reverse_cons]
    exact (lift ls 0 [] zero).mp ⟨r,path,h⟩
  · intro h
    have eq := List.reverse_reverse tr
    cases rev : tr.reverse with
    | nil =>
      rw [rev,List.reverse_nil] at eq
      subst tr
      cases h.2.1
    | cons x ls =>
      rw [rev,List.reverse_cons] at eq
      rw [← eq] at h
      have first := (past_good ls.reverse x [] (m := t.model.M) ⟨h.1,h.2.1⟩).2
      rw [isTraceCB,Pipeline.memB_iff,model] at first
      change x ∈ [Val.int 0] at first
      obtain rfl := List.mem_singleton.mp first
      obtain ⟨r,path,hit⟩ := (lift ls 0 [] zero).mpr h
      exact ⟨(fixed v).1,ls,r,rev,path,hit⟩

def faultAt (c : SpockIR.Ctx) (s : SpockIR.Val) : Prop :=
  ∃ i, i64 i = false ∧ c.successors s = .error (Ordered.overflow i)

/-- A failed expansion can end a trace, never extend one. This rules
out all proposed destinations, even those reachable by some other path. -/
theorem failed_end (v : Valid (requestAt f k) f.exterior.selection.key src) {t}
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (tr : List Val) :
    let c := Dump.Unary.run k
    let failed := IREnd c tr (faultAt c)
    (failed ↔ SourceEnd src tr (fun r => expansion (successors src r) = none)) ∧
    (failed ↔ CheckedEnd t.model.M tr (fun s => (t.model.M.evA (Model.env s) t.model.M.next).2 = true)) ∧
    (failed → ∀ x, clean t.model.M (x :: tr) = false ∧
      ¬ SourceEnd src (x :: tr) (fun _ => True) ∧ ¬ IREnd c (x :: tr) (fun _ => True)) := by
  obtain ⟨u,accepted,_,_,_,agree,lift⟩ := finite v
  have equal : t = u := Except.ok.inj (ok.symm.trans accepted)
  subst u
  let c := Dump.Unary.run k
  have source := (end_iff v tr (fun r => expansion (successors src r) = none) (faultAt c)
    (fun n => by
      rcases expansions v n with ⟨_,rows,done⟩ | ⟨err,h⟩
      · simp [faultAt,c,rows,done]
      · exact ⟨fun _ => h,fun _ => err⟩)).symm
  have checked := source.trans (lift tr _ (fun s => (t.model.M.evA (Model.env s) t.model.M.next).2 = true)
    (fun n => by
      obtain ⟨_,_,_,flag⟩ := agree n
      unfold targetEnv at flag
      simp [expansion,flag]))
  refine ⟨source,checked,?_⟩
  intro fail x
  obtain ⟨_,_,s,head,err⟩ := checked.mp fail
  cases tr with
  | nil => cases head
  | cons y past =>
    obtain rfl := Option.some.inj head
    have bad : clean t.model.M (x :: y :: past) = false := by simp [clean,err]
    have no : ¬ SourceEnd src (x :: y :: past) (fun _ => True) := by
      intro path
      have good := ((lift _ _ (fun _ => True) (fun _ => Iff.rfl)).mp path).1
      rw [bad] at good; contradiction
    exact ⟨bad,no,fun path => no ((end_iff v _ _ _ (fun _ => Iff.rfl)).mpr path)⟩

open Pipeline.Lowering (IRReach)

/-- Recover a finite witness for the particular reachable IR state.
No extra step is inserted for reset or for an empty suffix. -/
theorem finite_ir (v : Valid (requestAt f k) f.exterior.selection.key src) (s : SpockIR.Val) :
    IRReach (Dump.Unary.run k) s ↔ ∃ tr, IREnd (Dump.Unary.run k) tr (· = s) := by
  let c := Dump.Unary.run k
  have build {d} (h : IRReach c d) : ∃ ls, ∀ {more dst},
      Composed.Prog.Steps (irLine c) d more dst →
        Composed.Prog.Steps (irLine c) (state 0) (ls ++ more) dst := by
    induction h with
    | init eq mem _ =>
      obtain rfl := Except.ok.inj (eq.symm.trans (Dump.Unary.start k))
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨[],fun path => path⟩
    | step path eq mem keep ih =>
      obtain ⟨ls,extend⟩ := ih
      obtain ⟨j,rfl,_⟩ := ir_reflect v (.step path eq mem keep)
      refine ⟨ls ++ [.int j],?_⟩
      intro more dst tail
      rw [List.append_assoc,List.singleton_append]
      exact extend (.step ⟨⟨_,eq,mem⟩,keep,j,rfl,rfl⟩ tail)
  constructor
  · intro h
    obtain ⟨ls,extend⟩ := build h
    exact ⟨(Val.int 0 :: ls).reverse,⟨_,Dump.Unary.start k,.head _,Dump.Unary.permit _ _⟩,
      ls,s,List.reverse_reverse _,by simpa using extend (.refl _),rfl⟩
  · rintro ⟨_,⟨_,reset,mem,allowed⟩,_,_,_,path,rfl⟩
    suffices follow : ∀ {a b ls}, Composed.Prog.Steps (irLine c) a ls b →
        IRReach c a → IRReach c b from follow path (.init reset mem allowed)
    intro a b ls steps hit
    induction steps with
    | refl => exact hit
    | step edge _ ih =>
      obtain ⟨⟨_,done,inside⟩,keep,_⟩ := edge
      exact ih (.step hit done inside keep)

/-- Both raw returns pass typed membership at MAX-1. Neither extends
the supplied witness, although 1 is reachable by a clean reset edge. -/
theorem zero_escape :
    ∃ src t tr, Valid (family 0) "demo" src ∧ accept (family 0) "demo" = .ok t ∧
      tr.head? = some (Val.int (i64max-1)) ∧
      IREnd (Dump.Unary.run 0) tr (faultAt (Dump.Unary.run 0)) ∧
      SourceEnd src tr (fun r => expansion (successors src r) = none) ∧
      IREnd (Dump.Unary.run 0) [.int 1,.int 0] (· = state 1) ∧
      ∀ j ∈ [1,i64max], isTraceCB t.model.M (.int j :: tr) = true ∧
        clean t.model.M (.int j :: tr) = false ∧
        ¬ SourceEnd src (.int j :: tr) (fun _ => True) ∧
        ¬ IREnd (Dump.Unary.run 0) (.int j :: tr) (fun _ => True) := by
  obtain ⟨src,t,v,ok,_,_,hit,_,raw,err,_⟩ := zero_boundary
  obtain ⟨u,accepted,_,model,_,_,lift⟩ := finite v
  have equal : t = u := Except.ok.inj (ok.symm.trans accepted)
  subst u
  obtain ⟨tr,path⟩ := (finite_ir v _).mp hit
  have endpoint := (end_iff v tr (· = row "n" (i64max-1)) (· = state (i64max-1))
    (fun _ => by simp [row,state])).mpr path
  obtain ⟨_,valid,_,head,rfl⟩ := (lift tr _ (· = .int (i64max-1))
    (fun _ => by simp [row])).mp endpoint
  obtain ⟨start,ls,d,rev,steps,rfl⟩ := path
  have fail : IREnd (Dump.Unary.run 0) tr (faultAt (Dump.Unary.run 0)) :=
    ⟨start,ls,_,rev,steps,i64max+1,by decide,err⟩
  obtain ⟨source,_,stop⟩ := failed_end v ok tr
  refine ⟨src,t,tr,v,ok,head,fail,source.mp fail,?_,?_⟩
  · have next : (Dump.Unary.run 0).successors (state 0) = .ok [state 1,state 1] :=
      Dump.Unary.successors (by decide) (by decide) 0
    refine ⟨start,[.int 1],_,rfl,.step ⟨⟨_,next,.head _⟩,?_,1,rfl,rfl⟩ (.refl _),rfl⟩
    rw [SpockIR.Ctx.inModel,Dump.Unary.permit]; rfl
  · intro j member
    refine ⟨?_,stop fail _⟩
    cases tr with
    | nil => cases head
    | cons x past =>
      obtain rfl := Option.some.inj head
      rw [isTraceCB,valid,Bool.true_and,Pipeline.memB_iff,succsC,List.mem_filter]
      unfold targetEnv at raw
      rw [raw]
      refine ⟨?_,beq_iff_eq.mpr (by rw [model]; rfl)⟩
      exact List.mem_map_of_mem (f := Val.int) member

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
