import Pipeline.Surface.Tr.Preservation.Scoped

/-!
# Experimental #249, direct nested choices

The checker offset m counts down from 99968, with 30 more steps at
stepBranchAt. A direct choice spends two checker calls, one level of
source depth and two units of translation fuel. Siblings restart with
the same budgets and scope, keeping all earlier recordings.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)

structure CheckedAt (m d k : Nat) (e : SExpr) (w : Writes) : Prop where
  fit : Fits e.sp w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (Check.stepBranchAt (m+30) e (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    Preservation.Body id "n" cx Δ d k [] e

structure CheckedListAt (m d k lo hi : Nat) (es : List SExpr) (w : Writes) : Prop where
  fit : Fits ⟨lo,hi⟩ w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (visitAt m id es).run st = .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    ∀ e ∈ es, Preservation.Body id "n" cx Δ d k [] e

variable {m d k lo hi j : Nat} {p : Span} {es : List SExpr} {w : Writes} {s : Schema}

theorem CheckedListAt.nil : CheckedListAt m d k lo hi [] ⟨[],[]⟩ := by
  have all : ScopedList [("x",.int)] m d k lo hi [] ⟨[],[]⟩ := .nil
  exact ⟨all.fit,all.run,all.form⟩

theorem CheckedListAt.cons {e u} (first : CheckedAt m d k e u)
    (placed : Syntax.Inside ⟨lo,hi⟩ e.sp) (room : e.sp.hi < hi)
    (rest : CheckedListAt m d k e.sp.hi hi es w) :
    CheckedListAt m d k lo hi (e::es) (u.thenWrite w) := by
  have all : ScopedList [("x",.int)] m d k lo hi (e::es) (u.thenWrite w) :=
    .cons ⟨first.fit,first.run,first.form⟩ placed room ⟨rest.fit,rest.run,rest.form⟩
  exact ⟨all.fit,all.run,all.form⟩

open _root_.Surface.Check in
theorem CheckedListAt.runChoice (p : Span) {h id st} (all : CheckedListAt m d k lo hi es w)
    (a : Recording.Slots s h id st w.types) (live : Nested.Available ["x"] [] st) :
    (stepAt (m+31) (anyAt p es) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  have body : ScopedList [("x",.int)] m d k lo hi es w := ⟨all.fit,all.run,all.form⟩
  exact body.runChoice p a live

theorem CheckedListAt.choice (all : CheckedListAt m d (k+1) (p.lo+1) p.hi es w)
    (room : p.lo+1 < p.hi) :
    CheckedAt (m+2) (d+1) (k+3) (anyAt p es) w := by
  have body : ScopedList [("x",.int)] m d (k+1) (p.lo+1) p.hi es w := ⟨all.fit,all.run,all.form⟩
  have all := body.choice (p := p) room
  exact ⟨all.fit,all.run,all.form⟩

theorem CheckedAt.block {b} (fit : Fits p w) (a : Levels.Layer m d k b w) :
    CheckedAt m (d+1) (k+2) (blockAt p b) w := by
  refine ⟨fit,?_,fun vis fn hits disp names => .block _ _ (a.form vis fn hits disp names)⟩
  intro s h id st slots live
  rw [Check.stepBranchAt]
  exact a.run _ slots live

theorem InputAt.children (input : InputAt s j (d+1) (anyAt p es)) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ ∀ e ∈ es, InputAt s (j+1) d e := by
  exact InputIn.children (env := [("x",.int),("self",.state)]) (s := s)
    (j := j) (d := d) (p := p) (es := es) input

private theorem read_layout {lo pos e} (loc : Syntax.Located ⟨lo,pos⟩ e)
    (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,pos+11⟩) (fit : Fits e.sp w) :
    Syntax.Located ⟨89,233⟩ e ∧ Fits ⟨lo,pos+11⟩ (w.thenWrite (localResult pos)) := by
  have part := Mixed.within loc
  have left : Syntax.Inside ⟨lo,pos+11⟩ e.sp := by
    unfold Syntax.Inside at part ⊢
    dsimp at part ⊢
    omega
  have right : Syntax.Inside ⟨lo,pos+11⟩ ⟨pos,pos+10⟩ := by
    unfold Syntax.Inside at part ⊢
    dsimp at part ⊢
    omega
  have wide : Syntax.Located ⟨89,233⟩ e := by
    obtain ⟨j,q,hit,ok⟩ := loc
    exact ⟨j,q,hit,Syntax.Inside.trans (by
      unfold Syntax.Inside at inside ok ⊢
      dsimp at inside ok ⊢
      omega) ok⟩
  have ret := localResult_fit pos
  exact ⟨wide,fit.concat ret left right part.2.2⟩

/-- Leave room for the block, the state record and its local read.
The independent depth charge bounds j even at the last legal level. -/
private theorem InputAt.room {e} (input : InputAt s j d e)
    (depth : d+j = 15) (fuel : k+2*j = 996) :
    ∃ a b, d = a+3 ∧ k = b+12 := by
  obtain ⟨_,_,h⟩ := input
  exact ⟨d-3,k-12,by omega,by omega⟩

theorem guarded_checked_at {lo pos l r sp n} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp))
    (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,pos+11⟩)
    (input : InputAt s j d (guardedRead lo pos (.mk (.binary .lt l r) sp)))
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k (guardedRead lo pos (.mk (.binary .lt l r) sp)) (w.thenWrite (localResult pos)) := by
  obtain ⟨d,k,rfl,rfl⟩ := input.room depth fuel
  obtain ⟨wide,fit⟩ := read_layout loc inside (test.ranges loc)
  obtain ⟨_,run,size⟩ := input.condition
  obtain ⟨height,names,guard⟩ := checked_lt_at (k := k+5) (by omega) test wide run
    (by omega) (by omega)
  apply CheckedAt.block fit
  constructor
  · intro s h id st p a live
    exact require_read m pos _ p test (by omega) names a live
  · intro id cx Δ visible _ hits disp names
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
    obtain ⟨_,cond⟩ := guard (id := id) visible disp uses
    obtain ⟨seen,typed⟩ := visible "x" rfl
    exact .require _ cond (.ret _ _ rfl ((List.forall_mem_append.mp hits).1 _ (.head _))
      (.read (Witness.ident "x" (pos+7)) (later _ (.head _)) seen typed))

/-- After the final statement, the block returns the nearest x at pos.
The independent loop supplies both statement rules and the depth bound.
Every direct sibling starts with the original frame. -/
theorem sequence_checked_at {pos g ss} (shape : StatementsAt pos g ss lo w)
    (room : pos+10 < hi) (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,hi⟩)
    (enums : s.enums = [("E",["A","B"])])
    (input : InputAt s j d (blockAt ⟨lo,hi⟩ (ss,readX pos)))
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k (blockAt ⟨lo,hi⟩ (ss,readX pos)) w := by
  have all := ScopedArm.sequence (j := j) (m := m) (d := d) (k := k) shape room enums
    Aligned.start inside.1 inside.2.2 input (by omega) (by omega) (by omega) (by omega)
  exact ⟨all.fit,all.run,all.form⟩

theorem bind_checked_at {lo pos flat n e} (tree : Operand e w flat n) (bare : Unambiguous e)
    (loc : Syntax.Located ⟨lo,pos⟩ e) (inside : Syntax.Inside ⟨143,230⟩ (compute lo pos e).sp)
    (enums : s.enums = [("E",["A","B"])]) (input : InputAt s j d (compute lo pos e))
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k (compute lo pos e) (w.thenWrite (localResult pos)) := by
  have shape := StatementsAt.bind (p := ⟨lo,lo+1⟩) (pat := ⟨lo,lo+1⟩) (stmt := ⟨lo,pos⟩)
    (Witness.ident "x" lo) (by change "x" ≠ "self"; decide) tree bare loc
    (.finish (Mixed.within loc).2.2)
  exact sequence_checked_at shape (Nat.lt_succ_self _) inside enums input depth check fuel

theorem Leaf.checked {e} (leaf : Leaf e w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (inside : Syntax.Inside ⟨143,230⟩ e.sp) (input : InputAt s j d e)
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedAt m d k e w := by
  have all := leaf.scoped (j := j) (m := m) (d := d) (k := k) enums field Aligned.start inside
    input (by omega) (by omega) (by omega) (by omega)
  exact ⟨all.fit,all.run,all.form⟩

/-- Each recursive call receives a smaller source expression or the
remaining siblings. The budget equations are invariant across siblings. -/
theorem Direct.checked (tree : Direct lo hi es w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (lower : 143 ≤ lo) (upper : hi ≤ 230) (each : ∀ e ∈ es, InputAt s j d e)
    (depth : d+j = 15) (check : m+2*j = 99968) (fuel : k+2*j = 996) :
    CheckedListAt m d k lo hi es w := by
  have all := tree.scoped (j := j) (m := m) (d := d) (k := k) enums field Aligned.start lower
    upper each (by omega) (by omega) (by omega) (by omega)
  exact ⟨all.fit,all.run,all.form⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
