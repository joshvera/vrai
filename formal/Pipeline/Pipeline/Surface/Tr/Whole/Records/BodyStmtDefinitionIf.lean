import Pipeline.Surface.Tr.Whole.Records.BodyStmtDefinitionSites
import Pipeline.Surface.Tr.Whole.Records.BodyStmtIfWrites

/-! F0019, #440. Recover the actual test, block and alternative
intervals in a constant assignment, including early inference visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional.Recording
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyLayout.Conditions
open BodyHistory BodyHistory.Slots

variable {b a u z : St} {d i : Nat} {v : V} {p : Part} {ps : List Part}
  {rows : Array Row} {last root : SExpr} {sites : Array Span}
  {w : Option Check.Ty} {prior : Option V} {acc : Acc} {is : List Nat}

/-- Only the effect of a successful checker interval is needed here.
No assumption on the validity of an arbitrary input hint is required. -/
structure Interval (b : St) (ps : List Part) (z : St) : Prop where
  progress : Pass.Progress true b z
  safe : ∀ {k : Focus}, (ps.map (count k.key.span)).sum = 0 → State k b → State k z

theorem Interval.nil : Interval b [] b := ⟨.refl _,fun _ => id⟩

theorem Interval.append {qs} (pre : Interval b ps a) (post : Interval a qs z) :
    Interval b (ps ++ qs) z := by
  refine ⟨pre.progress.trans post.progress,?_⟩
  intro k zero h
  rw [List.map_append,List.sum_append,Nat.add_eq_zero_iff] at zero
  exact post.safe zero.2 (pre.safe zero.1 h)

theorem Interval.one (run : (Part.run d w p).run b = .ok (v,z)) : Interval b [p] z := by
  constructor
  · cases p with
    | expr => exact ((Pass.step d).exprAt _ _).progress (b := true) run
    | block => exact ((Pass.step d).blockAt _ _).progress (b := true) run
  intro k zero h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at zero
  have off : ∃ m, ByRole.Room k.key.span (BodyLimits.Occurrence.visit m p.node) 0 (role false) := by
    unfold count countAt at zero
    split at zero
    · assumption
    split at zero <;> contradiction
  obtain ⟨m,room⟩ := off
  have away : child k (BodyLimits.Occurrence.visit m p.node) :=
    fun _ => room.none ByRole.growsVisit
  cases p with
  | expr => exact ((Slots.step d).exprAt _ _ (child.expr (d := m) away) h run).1
  | block => exact ((Slots.step d).blockAt _ _ (child.block (d := m) away) h run).1

/-- The prefix and suffix exclude the selected call itself. -/
def Cut (b : St) (ps : List Part) (z : St) (p : Part) (a u : St) : Prop :=
  ∃ ls rs, ps = ls ++ p :: rs ∧ Interval b ls a ∧ Interval u rs z

theorem Cut.here (pre : Interval b ps a) : Cut b (ps ++ [p]) u p a u :=
  ⟨ps,[],rfl,pre,.nil⟩

theorem Cut.later {qs m} (cut : Cut b ps u p a m) (post : Interval u qs z) :
    Cut b (ps ++ qs) z p a m := by
  obtain ⟨ls,rs,rfl,pre,rest⟩ := cut
  exact ⟨ls,rs ++ qs,by simp,pre,rest.append post⟩

private theorem sumPerm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem Cut.frame {m endState} (cut : Cut b ps u p a m)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last)
    (order : (parts rows.toList ++ [Part.expr last]).Perm ps)
    (closing : Closing sites u endState) : PartFrame false b endState root a m p := by
  obtain ⟨ls,rs,rfl,pre,post⟩ := cut
  intro sp cost
  have hit := countPositive (p := p) (sp := sp) cost
  have total := sumPerm (order.map (count sp))
  rw [List.map_append (l₁ := ls),List.sum_append,List.map_cons,List.sum_cons] at total
  refine ⟨fun n x y run => ?_,?_⟩
  · change x.count (pin sp) + 1 ≤ y.count (pin sp)
    have := chain.cost sp n x y run
    omega
  intro n room
  have bound := Room.bound room (chain.cost sp n)
  have apart : sp ∉ root.sp :: sites.toList := by
    intro mem
    rw [stamp,ite_eq_left mem] at bound
    omega
  refine ⟨fun _ eq => apart (by rw [eq]; exact List.mem_cons_self),
    countRoom (p := p) (sp := sp) (by omega),?_⟩
  intro k same
  have left : (ls.map (count sp)).sum = 0 := by omega
  have right : (rs.map (count sp)).sum = 0 := by omega
  rw [← same] at left right
  have good : Good k sites := by
    intro s mem _ eq
    exact apart (.tail _ ((eq.trans same) ▸ mem))
  obtain ⟨_,_,_,_,closeRun⟩ := closing
  exact ⟨pre.safe left,fun h => (closeSafe good (post.safe right h) closeRun).1⟩

/-- A saved block is skipped in the loop. All other rows still
contribute both visits. -/
private theorem skipUnchanged {vs : Array (Option V)} (miss : i ∉ is)
    (lt : ∀ j ∈ is, j < vs.size) :
    pending rows (vs.set! i (some v)) is = pending rows vs is := by
  unfold pending
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  have ne : i ≠ j := fun eq => miss (eq.symm ▸ mem)
  simp [lt j mem,ne]

private theorem initial (rows : Array Row) :
    pending rows (blank rows) (List.range rows.size) = parts rows.toList := by
  have indices : (List.range rows.size).map (fun i => rows[i]!) = rows.toList := by
    apply List.ext_getElem (by simp)
    intro i h lt
    simp
    exact getElem!_pos rows i (by simpa using lt)
  unfold parts
  rw [← indices,List.flatMap_map]
  unfold pending
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  simp [blank,List.mem_range.mp mem]

private theorem firstBlock (lt : i < rows.size) :
    (parts rows.toList).Perm (.block rows[i]!.2 ::
      pending rows ((blank rows).set! i (some v)) (List.range rows.size)) := by
  rw [← initial]
  obtain ⟨ls,rs,split⟩ := List.mem_iff_append.mp (List.mem_range.mpr lt)
  have nd := List.nodup_range (n := rows.size)
  rw [split,List.nodup_append,List.nodup_cons] at nd
  have bound : ∀ j ∈ ls ++ i :: rs, j < (blank rows).size := by
    rw [← split]
    simpa only [blank,Array.size_map] using
      (fun j h => List.mem_range.mp h : ∀ j ∈ List.range rows.size, j < rows.size)
  have left := skipUnchanged (rows := rows) (v := v) (i := i)
    (is := ls) (fun h => nd.2.2 i h i List.mem_cons_self rfl)
    (fun j h => bound j (List.mem_append_left _ h))
  have right := skipUnchanged (rows := rows) (v := v) nd.2.1.1
    (fun j h => bound j (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  rw [split]
  unfold pending at left right ⊢
  rw [List.flatMap_append,List.flatMap_append,left]
  simp only [List.flatMap_cons,right]
  simp [blank,lt]
  exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans List.perm_middle

/-- A saved result names the actual invocation and both surrounding
intervals. It is never obtained by rerunning a branch under a new hint. -/
def Seen (d : Nat) (b : St) (ps : List Part) (z : St) (p : Part)
    (w : Option Check.Ty) (v : V) : Prop :=
  ∃ a u, (Part.run d w p).run a = .ok (v,u) ∧ Cut b ps z p a u

theorem Seen.later {qs} (seen : Seen d b ps u p w v) (post : Interval u qs z) :
    Seen d b (ps ++ qs) z p w v := by
  obtain ⟨_,_,run,cut⟩ := seen
  exact ⟨_,_,run,cut.later post⟩

theorem Seen.here (pre : Interval b ps a) (run : (Part.run d w p).run a = .ok (v,z)) :
    Seen d b (ps ++ [p]) z p w v := ⟨_,_,run,.here pre⟩

structure Saved (d : Nat) (b : St) (rows : Array Row) (last : SExpr) (prior : Option V)
    (is : List Nat) (acc : Acc) (u : St) (ps : List Part) : Prop where
  path : Interval b ps u
  order : (parts rows.toList ++ [Part.expr last]).Perm
    (ps ++ pending rows acc.2.2 is ++ (if prior.isNone then [Part.expr last] else []))
  test : ∀ j, j < rows.size → j ∉ is → ∃ x, Seen d b ps u (.expr rows[j]!.1) (some .bool) x
  block : ∀ j, j < rows.size → ∀ y, acc.2.2[j]! = some y →
    ∃ hint, Seen d b ps u (.block rows[j]!.2) hint y
  alt : ∀ y, prior = some y → Seen d b ps u (.expr last) none y

private theorem seed (init : Start d b rows last w u acc prior) :
    ∃ ps, Saved d b rows last prior (List.range rows.size) acc u ps := by
  have unused : ∀ j, j < rows.size → (blank rows)[j]! = none := by
    intro j lt
    simp [blank,lt]
  cases init with
  | direct | contextual =>
    refine ⟨[],.nil,by simp [initial],fun j lt h => (h (List.mem_range.mpr lt)).elim,
      ?_,by simp⟩
    intro j lt y hit
    rw [unused j lt] at hit
    contradiction
  | @block i v u _ lt run =>
    refine ⟨[.block rows[i]!.2],.one (d := d) run,?_,
      fun j h past => (past (List.mem_range.mpr h)).elim,?_,by simp⟩
    · exact (firstBlock (v := v) lt).append_right [.expr last]
    intro j bound y hit
    change ((blank rows).set! i (some v))[j]! = some y at hit
    by_cases eq : i = j
    · subst j
      simp [blank,lt] at hit
      subst y
      exact ⟨none,b,u,run,[],[],rfl,.nil,.nil⟩
    simp [blank,bound,eq] at hit
  | @final v u _ _ run =>
    refine ⟨[.expr last],.one (d := d) run,?_,
      fun j h past => (past (List.mem_range.mpr h)).elim,?_,?_⟩
    · simp only [initial,Option.isNone_some,Bool.false_eq_true,↓reduceIte,List.append_nil]
      exact List.perm_append_comm
    · intro j lt y hit
      rw [unused j lt] at hit
      contradiction
    intro y eq
    cases eq
    exact ⟨b,u,run,[],[],rfl,.nil,.nil⟩

/-- The initial visit may already have filled the current block slot.
The test still runs. A block that has not run is appended after it. -/
theorem prefixVisits (pre : Prefix d b rows last w prior is acc u) :
    ∃ ps, Saved d b rows last prior is acc u ps := by
  induction pre with
  | first init => exact seed init
  | @next i is acc a x m next z before test step ih =>
    obtain ⟨ps,log⟩ := ih
    obtain ⟨nd,size,bounds⟩ := before.pending
    have seen : Interval a [.expr rows[i]!.1] m := .one (d := d) test
    have testAt : ∀ j, j < rows.size → j ∉ is →
        ∃ y, Seen d b (ps ++ [.expr rows[i]!.1]) m (.expr rows[j]!.1) (some .bool) y := by
      intro j lt later
      by_cases eq : j = i
      · subst j
        exact ⟨x,.here log.path test⟩
      obtain ⟨_,hit⟩ := log.test j lt (by simp [eq,later])
      exact ⟨_,hit.later seen⟩
    have perm := log.order
    cases step with
    | skip filled =>
      refine ⟨_,log.path.append seen,?_,testAt,?_,fun y h => (log.alt y h).later seen⟩
      · simpa only [pending,List.flatMap_cons,filled,Bool.false_eq_true,↓reduceIte,List.cons_append,
          List.nil_append,List.append_assoc] using perm
      intro j lt y hit
      obtain ⟨_,got⟩ := log.block j lt y hit
      exact ⟨_,got.later seen⟩
    | @block y _ free run =>
      have block : Interval m [.block rows[i]!.2] z := .one (d := d) run
      have slot : (save acc i y).2.2 = acc.2.2.set! i (some y) := by
        unfold save
        split <;> rfl
      refine ⟨_,(log.path.append seen).append block,?_,?_,?_,?_⟩
      · have miss := (List.nodup_cons.mp nd).1
        have small : ∀ j ∈ is, j < acc.2.2.size := by
          intro j mem
          rw [size]
          exact (bounds j (List.mem_cons_of_mem _ mem)).1
        rw [slot,skipUnchanged miss small]
        simpa only [pending,List.flatMap_cons,free,↓reduceIte,List.cons_append,
          List.nil_append,List.append_assoc] using perm
      · intro j lt past
        obtain ⟨_,got⟩ := testAt j lt past
        exact ⟨_,got.later block⟩
      · intro j lt v hit
        rw [slot] at hit
        have bound : j < acc.2.2.size := by rwa [size]
        by_cases eq : i = j
        · subst j
          simp [bound] at hit
          subst v
          exact ⟨_,.here (log.path.append seen) run⟩
        have same : acc.2.2[j]! = some v := by simpa [bound,eq] using hit
        obtain ⟨_,got⟩ := log.block j lt v same
        exact ⟨_,(got.later seen).later block⟩
      · exact fun v h => ((log.alt v h).later seen).later block

/-- The selected visit is framed through the conditional's closing
writes. The expression's own final type write is handled by Finish. -/
def Framed (d : Nat) (b z : St) (root : SExpr) (p : Part) (w : Option Check.Ty) (v : V) : Prop :=
  ∃ a u, (Part.run d w p).run a = .ok (v,u) ∧ a.record = b.record ∧
    PartFrame false b z root a u p ∧ a.cur = b.cur ∧ Pass.During u z

theorem Seen.frame (seen : Seen d b ps u p w v)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last)
    (order : (parts rows.toList ++ [Part.expr last]).Perm ps) (closing : Closing sites u z) :
    Framed d b z root p w v := by
  obtain ⟨a,m,run,cut⟩ := seen
  have frame : PartFrame false b z root a m p := cut.frame chain order closing
  obtain ⟨_,_,_,left,right⟩ := cut
  obtain ⟨_,_,_,_,finish⟩ := closing
  exact ⟨a,m,run,left.progress.record,frame,left.progress.cur,
    (right.progress.trans (closePass.progress (b := true) finish)).during⟩

structure Frames (d : Nat) (b z : St) (root : SExpr) (rows : Array Row) (last : SExpr)
    (sites : Array Span) (out : Acc) (final : V) : Prop where
  path : ∃ ps u, (parts rows.toList ++ [Part.expr last]).Perm ps ∧ Interval b ps u ∧ Closing sites u z
  test : ∀ j, j < rows.size → ∃ x, Framed d b z root (.expr rows[j]!.1) (some .bool) x
  block : ∀ j, j < rows.size → ∀ y, out.2.2[j]! = some y →
    ∃ hint, Framed d b z root (.block rows[j]!.2) hint y
  alt : ∃ hint, Framed d b z root (.expr last) hint final

/-- A final alternative used as the seed does not run a second time.
Otherwise it follows the last test and block. -/
theorem scheduled (h : Schedule d b rows sites last w v z)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last) :
    Frames d b z root rows last sites h.out h.final := by
  obtain ⟨prior,out,loopEnd,pre,before,hint,final,after,joinStart,alt,join⟩ := h
  obtain ⟨ps,log⟩ := prefixVisits pre
  have order := log.order
  have closing : Closing sites joinStart z := ⟨_,_,_,_,join⟩
  cases alt with
  | usual run =>
    have right : Interval loopEnd [.expr last] _ := Interval.one (d := d) run
    simp only [pending,List.flatMap_nil,List.append_nil,Option.isNone_none,↓reduceIte] at order
    constructor
    · exact ⟨_,_,order,log.path.append right,closing⟩
    · intro j lt
      obtain ⟨_,seen⟩ := log.test j lt (by simp)
      exact ⟨_,(seen.later right).frame chain order closing⟩
    · intro j lt y hit
      obtain ⟨_,seen⟩ := log.block j lt y hit
      exact ⟨_,(seen.later right).frame chain order closing⟩
    · exact ⟨out.1,(Seen.here (d := d) (p := .expr last) log.path run).frame chain order closing⟩
  | early _ _ run =>
    simp only [pending,List.flatMap_nil,List.append_nil,Option.isNone_some,
      Bool.false_eq_true,↓reduceIte] at order
    constructor
    · exact ⟨_,_,order,log.path,closing⟩
    · intro j lt
      obtain ⟨_,seen⟩ := log.test j lt (by simp)
      exact ⟨_,seen.frame chain order closing⟩
    · intro j lt y hit
      obtain ⟨_,seen⟩ := log.block j lt y hit
      exact ⟨_,seen.frame chain order closing⟩
    · exact ⟨none,(log.alt _ rfl).frame chain order closing⟩

open BodyStmt.Paths (DefinitionSites Finish)
open BodyLimits (ScanCx)
open Front (lay layDepth)
variable {q : ScanCx} {st : St} {σ : TypedTLA.Ty}

/-- The child has its original input state and hint. Its protected
interval is ready for recursive translation at the inferred layout. -/
def Checked (q : ScanCx) (d : Nat) (st : St) (x : SExpr) (σ : TypedTLA.Ty)
    (parent finish : St) : Prop :=
  ∃ a u w v, (Check.exprAt d x w).run a = .ok (v,u) ∧ a.record = true ∧
    DefinitionSites q a u x ∧ a.cur = parent.cur ∧ Pass.During u finish ∧
    lay st layDepth v.ty = some σ

/-- The branch's own value loop fixes the result type. A name position
can then recover its recording without assuming a callable frame. -/
def CheckedBlock (q : ScanCx) (d : Nat) (st : St) (ss : List SStmt) (x : SExpr)
    (σ : TypedTLA.Ty) (parent finish : St) : Prop :=
  ∃ a u w v, (values d w ss x).run a = .ok (v,u) ∧ a.record = true ∧
    a.cur = parent.cur ∧ Pass.During u finish ∧
    lay st layDepth v.ty = some σ ∧
    ∀ {base n cx b e t k}, BodyExpr.NameVisit d x w base a ss n cx b e t k →
      ∃ y z, (Check.exprAt d e t).run b = .ok (y,z) ∧ DefinitionSites q b z e

structure Children (q : ScanCx) (d : Nat) (st : St) (rows : Array Row) (last : SExpr)
    (σ : TypedTLA.Ty) (parent finish : St) : Prop where
  test : ∀ i, i < rows.size → Checked q d st rows[i]!.1 .bool parent finish
  block : ∀ i, i < rows.size → ∀ ss x pos, rows[i]!.2 = .mk ss x pos → CheckedBlock q (d-1) st ss x σ parent finish
  alt : Checked q d st last σ parent finish

private theorem present (chain : Chain root rows.toList (root.sp :: sites.toList) last) :
    0 < rows.size := by
  have ne : rows.toList ≠ [] := by
    generalize eq : rows.toList = rs at chain ⊢
    cases chain <;> simp
  simpa using List.length_pos_iff.mpr ne

theorem children {mid} (h : Schedule d b rows sites last w v mid)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last)
    (active : b.record = true) (input : DefinitionSites q b z root)
    (exit : Finish root mid z) (layout : lay st layDepth v.ty = some σ) :
    Children q d st rows last σ b mid := by
  have frames := scheduled h chain
  have nonempty := present chain
  obtain ⟨final,blocks⟩ := h.layouts nonempty
  constructor
  · intro i lt
    obtain ⟨x,a,u,test,flag,frame,unit,post⟩ := frames.test i lt
    change (Check.exprAt d rows[i]!.1 (some .bool)).run a = .ok (x,u) at test
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr test
    exact ⟨_,_,_,_,test,flag.trans active,input.branch exit flag frame,unit,post,trace.boolLayout⟩
  · intro i lt ss x pos shape
    obtain ⟨y,slot,_⟩ := h.atRow lt
    obtain ⟨hint,a,u,run,flag,frame,unit,post⟩ := frames.block i lt y slot
    have ty := (blocks i lt y slot st layDepth).trans layout
    rw [shape] at frame run
    change (Check.blockAt d (.mk ss x pos) hint).run a = .ok (y,u) at run
    cases d with
    | zero => rw [Check.blockAt] at run; contradiction
    | succ d =>
      rw [blockRun] at run
      obtain ⟨start,stop,enter,seq,leave⟩ := scopeRun run
      obtain ⟨_,_,tailRun,done⟩ := bindRun seq
      cases done
      have on : start.record = true := by cases enter; exact flag.trans active
      have back := (Pass.Safe.leave.progress (b := true) leave).during.trans post
      refine ⟨_,_,_,_,tailRun,on,by cases enter; exact unit,back,by split at ty <;> exact ty,?_⟩
      intro base n cx state e t k atArg
      obtain ⟨_,_,child,whereAt⟩ := Paths.namePosition atArg tailRun
      exact ⟨_,_,child,input.scopedInput exit flag frame enter leave whereAt atArg.progress.record⟩
  · obtain ⟨hint,a,u,run,flag,frame,unit,post⟩ := frames.alt
    exact ⟨a,u,hint,h.final,run,flag.trans active,input.branch exit flag frame,
      unit,post,(final st layDepth).trans layout⟩

private theorem fixedHint {t} (pre : Prefix d b rows last (some t) prior is acc u) :
    acc.1 = some t := by
  induction pre with
  | first init =>
    cases init with
    | direct | contextual => rfl
    | block seek | final seek => exact nomatch seek.1
  | next _ _ step ih =>
    cases step with
    | skip => exact ih
    | block => simp [save,ih]

/-- In a membership probe the integer hint reaches every row. Its
result cannot be a bit-vector that needs replay without the hint. -/
theorem hintedLayout {t test yes no s}
    (run : (Check.exprBodyAt (d+1) (.mk (.if_ test yes (some no)) s) (some t)).run b =
      .ok (v,z)) : BodyExpr.LayoutEq v.ty t := by
  cases d with
  | zero =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [Expr.k] at run
    rw [Check.ifExprAt] at run
    contradiction
  | succ d =>
    obtain ⟨rows,sites,last,chain,⟨h⟩⟩ := fromBody run
    have nonempty := present chain
    obtain ⟨y,hit,_⟩ := h.atRow nonempty
    have eq := (h.layouts nonempty).2 0 nonempty y hit
    have bound : 0 < h.out.2.2.size := by rw [h.pre.pending.2.1]; exact nonempty
    obtain ⟨ty,hint,ly⟩ := h.pre.aligned.slots 0 bound y hit
    cases hint.symm.trans (fixedHint h.pre)
    exact fun st n => (eq st n).symm.trans (ly st n)

/-- The last alternative can lose one empty wrapper. The span of
that wrapper is still a distinct source occurrence. -/
inductive Peeled : SExpr → Span → Prop where
  | last {x pos sp} : Peeled (.mk (.block (.mk [] x pos)) sp) sp
  | more {test yes no s sp} : Peeled no sp →
      Peeled (.mk (.if_ test yes (some no)) s) sp

local notation "walk" => BodyLimits.Occurrence.visit

private theorem stampCost {s sp : Span} :
    Cost sp (BodyLimits.Occurrence.add .expression s) (stamp sp [s]) := by
  unfold stamp
  split
  · rename_i mem
    obtain rfl := List.mem_singleton.mp mem
    intro x y run
    cases run
    change x.count (pin sp) + 1 ≤ (pin sp :: x).count (pin sp)
    simp
  · exact growsAdd

/-- Unlike Chain.cost this charges for a peeled span in addition to
the visited parts and the conditional stamps. A collision with any
of them would exceed the selected occurrence budget. -/
theorem Peeled.cost {rs spans sp} (peeled : Peeled root sp)
    (chain : Chain root rs spans last) (n : Nat) :
    Cost sp (walk n (.expr root))
      (1 + stamp sp spans + ((parts rs ++ [Part.expr last]).map (count sp)).sum) := by
  induction peeled generalizing rs spans n with
  | @last x pos sp =>
    cases chain
    simp only [stamp,List.not_mem_nil,↓reduceIte,parts,List.flatMap_nil,List.nil_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit]
      dsimp only [finish,Expr.k]
      apply Cost.seq
      · simpa [stamp] using (stampCost (sp := sp) (s := sp))
      cases n with
      | zero => intro _ _ h; contradiction
      | succ n =>
        rw [blockSites,← Nat.zero_add (count sp (.expr x))]
        exact Cost.seq (growsList fun _ => growsStmt) (countCost (p := .expr x))
  | @more test yes no s sp _ ih =>
    cases chain with
    | last final => exact (final _ _ _ rfl).elim
    | @more _ _ _ _ rs spans _ tail =>
      cases n with
      | zero => intro _ _ h; contradiction
      | succ n =>
        have tests := countCost (p := .expr test) (m := n) (sp := sp)
        have block := countCost (p := .block yes) (m := n) (sp := sp)
        have all := (stampCost (s := s) (sp := sp)).seq (tests.seq (block.seq (ih tail n)))
        rw [BodyLimits.Occurrence.visit]
        dsimp only
        have le : stamp sp (s :: spans) ≤ stamp sp [s] + stamp sp spans := by
          unfold stamp
          split
          · rename_i mem
            rcases List.mem_cons.mp mem with rfl | h
            · rw [ite_eq_left List.mem_cons_self]; omega
            · rw [ite_eq_left h]; omega
          · exact Nat.zero_le _
        intro a b run
        specialize all a b run
        simp only [parts,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons] at all ⊢
        omega

theorem Peeled.skipped {mid sp} (peeled : Peeled root sp)
    (h : Schedule d b rows sites last w v mid)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last)
    (exit : Finish root mid z) : BodyLayout.Skipped root sp b z := by
  obtain ⟨ps,u,order,log,_,_,_,_,closeRun⟩ := (scheduled h chain).path
  have total := sumPerm (order.map (count sp))
  constructor
  · intro n x y hit
    have := peeled.cost chain n x y hit
    omega
  intro k n eq room start
  have bound := Room.bound room (peeled.cost chain n)
  have apart : sp ∉ root.sp :: sites.toList := by
    intro mem
    rw [stamp,ite_eq_left mem] at bound
    omega
  have zero : (ps.map (count k.key.span)).sum = 0 := by rw [eq]; omega
  have good : Good k sites := by
    intro s mem _ clash
    exact apart (.tail _ ((clash.trans eq) ▸ mem))
  apply exit.keep _ (closeSafe good (log.safe zero start) closeRun).1
  exact fun _ clash => apart (List.mem_cons.mpr (.inl (clash.trans eq).symm))

theorem peeledAbsent {test yes no s mid sp}
    (run : (Check.exprBodyAt (d+2) (.mk (.if_ test yes (some no)) s) w).run b = .ok (v,mid))
    (input : DefinitionSites q b z (.mk (.if_ test yes (some no)) s))
    (exit : Finish (.mk (.if_ test yes (some no)) s) mid z)
    (peeled : Peeled no sp) :
    q.toCx.tyAtRec q.toCx.unit sp = none ∧ q.toCx.wantAtRec q.toCx.unit sp = none := by
  obtain ⟨rows,sites,last,chain,⟨h⟩⟩ := fromBody run
  exact input.skipped ((Peeled.more peeled).skipped h chain exit)

private theorem captureLoop {α β : Type} {xs : List α} {init result : β}
    {step : α → β → Check.M (ForInStep β)}
    (run : (forIn xs init step).run b = .ok (result,z))
    (keep : ∀ x acc s out t, (step x acc).run s = .ok (out,t) →
      ∀ {k : Focus}, State k s → State (Slots.save k t) t)
    {k : Focus} (start : State k b) : State (Slots.save k z) z := by
  induction xs generalizing b init k with
  | nil =>
    cases run
    exact start.capture rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,_,head,rest⟩ := bindRun run
    have middle := keep _ _ _ _ _ head start
    cases v with
    | done => cases rest; exact middle
    | yield => exact ih (k := Slots.save k _) rest middle

set_option maxHeartbeats 1200000 in
private theorem captureClose {k : Focus} (closing : Closing sites b z)
    (start : State k b) : State (Slots.save k z) z := by
  obtain ⟨first,vs,last,out,run⟩ := closing
  unfold close at run
  cases first <;> dsimp only at run
  all_goals
    obtain ⟨ty,_,join,post⟩ := bindRun run
    have keep := captureLoop join (by
      intro x acc s out t step k h
      split at step <;> cases step <;>
        exact h.capture rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) start
    obtain ⟨_,_,get,done⟩ := bindRun post
    cases get
    split at done
    · obtain ⟨_,_,writes,last⟩ := bindRun done
      cases last
      rw [← Array.forIn_toList] at writes
      refine captureLoop (k := Slots.save k _) writes ?_ keep
      intro sp acc s out t step k h
      obtain ⟨_,_,read,rest⟩ := bindRun step
      cases read
      repeat' first
        | split at rest
        | simp only [StateT.run_bind,StateT.run_set,StateT.run_pure,pure_bind] at rest
        | cases rest
      all_goals exact h.capture rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · cases done
      exact keep

private theorem apartRoot {sp s : Span} {rs spans} {n : Nat}
    (chain : Chain root rs (s :: spans) last) (hit : sp ∈ spans)
    (room : Room sp (walk n (.expr root)) 1) : s ≠ sp := by
  intro eq
  subst s
  cases chain with
  | @more test yes no _ _ _ _ tail =>
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit] at room
      dsimp only at room
      have first := stampCost (s := sp) (sp := sp)
      have rest := tail.cost sp n
      have bound := Room.bound room (first.seq (Cost.seq growsVisit (Cost.seq growsVisit rest)))
      rw [stamp,ite_eq_left List.mem_cons_self,stamp,ite_eq_left hit] at bound
      omega

open BodyStmt.Paths (AssignmentWrite)

/-- The join stamps every nested row after all operand checks.
Save the post-join slot, then protect it through the outer check. -/
theorem stamped {mid sp} (h : Schedule d b rows sites last w v mid)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last)
    (hit : sp ∈ sites.toList) (exit : Finish root mid z) :
    AssignmentWrite b z root sp mid := by
  obtain ⟨ps,u,order,log,closing⟩ := (scheduled h chain).path
  have total := sumPerm (order.map (count sp))
  have cost := chain.cost sp
  have mem : sp ∈ root.sp :: sites.toList := .tail _ hit
  constructor
  · intro n x y run
    have bound := cost n x y run
    rw [stamp,ite_eq_left mem] at bound
    omega
  intro mode n k start _ room
  have bound := Room.bound room (cost n)
  rw [stamp,ite_eq_left mem] at bound
  have zero : (ps.map (count sp)).sum = 0 := by omega
  have held := captureClose closing (log.safe (k := k) zero start)
  exact ⟨exit.keep (fun _ => apartRoot chain hit room) held,held⟩

/-- Read the ordinary constant stamp in the caller's table. If a
destination is present the committed conversion must share its layout. -/
theorem stampRead {mid sp} (h : Schedule d b rows sites last w v mid)
    (chain : Chain root rows.toList (root.sp :: sites.toList) last)
    (hit : sp ∈ sites.toList) (exit : Finish root mid z)
    (active : b.record = true) (input : DefinitionSites q b z root)
    (site : BodyLimits.site q sp = .ok ()) (layout : lay q.toCx.st layDepth v.ty = some σ) :
    q.toCx.tyAtRec q.toCx.unit sp = some v.ty ∧
    ∀ dst, q.toCx.wantAtRec q.toCx.unit sp = some dst → lay q.toCx.st layDepth dst = some σ := by
  obtain ⟨ordinary,survives,target⟩ := input.saved (stamped h chain hit exit)
  have record : mid.record = true := by
    obtain ⟨_,_,_,log,_,_,_,_,run⟩ := (scheduled h chain).path
    exact (closePass.progress (b := true) run).record.trans (log.progress.record.trans active)
  have read : q.toCx.tyAtRec q.toCx.unit sp = some v.ty :=
    survives.2.trans (closeWrites h.join record hit _ (by intro on; rw [ordinary] at on; contradiction))
  exact ⟨read,target site (Option.bind_eq_some_iff.mpr ⟨_,read,layout⟩)⟩

/-- Align the statement schedule with the expression lane's source
rows. The final expression retains the original wrapper until ifElse. -/
structure Joined (q : ScanCx) (d : Nat) (rs : List Row) (spans : List Span)
    (last : SExpr) (σ : TypedTLA.Ty) (parent finish : St) : Prop where
  row : ∀ {test ss x pos}, (test,_root_.Surface.Block.mk ss x pos) ∈ rs →
    Checked q d q.toCx.st test .bool parent finish ∧ CheckedBlock q (d-1) q.toCx.st ss x σ parent finish
  alt : Checked q d q.toCx.st (BodyExpr.ifElse last) σ parent finish
  stamp : ∀ {sp}, sp ∈ spans → BodyLimits.site q sp = .ok () →
    BodyExpr.NumericRead q.toCx sp σ ∧
      ∀ dst, q.toCx.wantAtRec q.toCx.unit sp = some dst → lay q.toCx.st layDepth dst = some σ

theorem joined {test yes no s mid}
    (rest : BodyExpr.IfChain no rows sites last)
    (run : (Check.exprBodyAt (d+2) (.mk (.if_ test yes (some no)) s) w).run b = .ok (v,mid))
    (active : b.record = true) (input : DefinitionSites q b z (.mk (.if_ test yes (some no)) s))
    (exit : Finish (.mk (.if_ test yes (some no)) s) mid z)
    (layout : lay q.toCx.st layDepth v.ty = some σ) :
    Joined q d ((test,yes)::rows.toList) sites.toList last σ b mid := by
  obtain ⟨all,spans,_,chain,⟨h⟩⟩ := fromBody run
  obtain ⟨eq,ss,rfl⟩ := chain.unique (.more rest.shared)
  have parts := children h chain active input exit layout
  refine ⟨?_,parts.alt,?_⟩
  · intro t bindings x pos mem
    rw [← eq] at mem
    obtain ⟨i,lt,hit⟩ := List.getElem_of_mem mem
    have bound : i < all.size := by simpa using lt
    have row : all[i]! = (t,_root_.Surface.Block.mk bindings x pos) := by
      rw [getElem!_pos all i bound]
      simpa using hit
    have cond := parts.test i bound
    rw [row] at cond
    exact ⟨cond,parts.block i bound bindings x pos (by rw [row])⟩
  · intro sp hit site
    rw [← (List.cons.inj ss).2] at hit
    obtain ⟨read,target⟩ := stampRead h chain hit exit active input site layout
    exact ⟨Option.bind_eq_some_iff.mpr ⟨_,read,layout⟩,target⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Conditional.Recording
