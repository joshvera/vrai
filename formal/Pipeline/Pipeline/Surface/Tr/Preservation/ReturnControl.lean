import Pipeline.Surface.Tr.Preservation.Placement

/-! # Experimental #249, outer returns at the legacy and latest legal sites -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

def setInt (x : String) (lo hi : Nat) (e : SExpr) : SStmt :=
  .let_ (.mk (.path (Witness.path x lo)) ⟨lo,lo+1⟩) none e ⟨lo,hi⟩

def readAt (x : String) (lo : Nat) : LocalRef :=
  ⟨Witness.ident x lo,(Witness.ident x lo).span,(Witness.ident x lo).span⟩

namespace ChoiceList

theorem atInput {g src ps t} (v : Valid g "demo" src) (c : Corresponds g src ps t)
    (n : Int) (ns : List Int) (err : Bool) (seen : observed g n (ns.map (row "n"),err)) :
    t.model.M.evA (targetEnv n) t.model.M.next = (ns.map TypedTLA.Val.int,err) := by
  obtain ⟨_,u,run⟩ := seen
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  exact c.outcome run

def belowFive (x : String) (lo : Nat) : SStmt :=
  .require (.mk (.binary .lt (Witness.ref x lo) (.mk (.int 5) ⟨lo+1,lo+2⟩)) ⟨lo,lo+2⟩) ⟨lo,lo+2⟩

theorem shiftThen {pos g ss w lo} (x : String) (start : Nat) (q : Int)
    (src : x ≠ "self") (loc : Syntax.Located ⟨lo,pos⟩ (Levels.shift start q))
    (rest : StatementsAt pos g ss (start+3) w) :
    StatementsAt pos g (setInt x start (start+3) (Levels.shift start q) :: ss) lo
      ((Levels.shiftWrites start).thenWrite w) := by
  obtain ⟨_,tree⟩ := Levels.shift_tree start q
  exact .bind (Witness.ident x start) src tree (by intro r h; cases h) loc rest

private theorem aliasThen {pos g ss w} (lo : Nat)
    (loc : Syntax.Located ⟨lo,pos⟩ (Witness.ref "x" (lo+1)))
    (rest : StatementsAt pos g ss (lo+2) w) :
    StatementsAt pos g (setInt "y" lo (lo+2) (Witness.ref "x" (lo+1)) :: ss) lo
      ((Writes.mk [(⟨lo+1,lo+2⟩,.number)] [(⟨lo+1,lo+2⟩,"x")]).thenWrite w) := by
  have bare : Unambiguous (Witness.ref "x" (lo+1)) := by
    rintro ⟨u,p,s⟩ eq
    cases eq
    change "x" ≠ "self" ∧ "x" ≠ "A" ∧ "x" ≠ "B"
    decide
  exact .bind (Witness.ident "y" lo) (by change "y" ≠ "self"; decide)
    (.use (readAt "x" (lo+1))) bare loc rest

/-- The sequence also fits the old empty-level layout. Its second
initializer reads y and the next sibling sees the original x. -/
def aliasBody := [setInt "y" 163 165 (Witness.ref "x" 164),
  setInt "x" 165 168 (.mk (.binary .add (Witness.ref "y" 166) (.mk (.int 2) ⟨167,168⟩)) ⟨166,168⟩)]
def aliasReturn := [result 143 12,readX 153,nestedAt 163 aliasBody [],readX 181]

theorem alias_return_arms : ∃ w, Arms 143 aliasReturn w ∧ w.names =
    [(⟨188,189⟩,"x"),(⟨175,176⟩,"x"),(⟨166,167⟩,"y"),(⟨164,165⟩,"x"),(⟨160,161⟩,"x")] := by
  have last := StatementsAt.bind (pos := 168) (lo := 165) (p := ⟨165,166⟩) (pat := ⟨165,166⟩)
    (stmt := ⟨165,168⟩) (Witness.ident "x" 165) (by decide)
    (.pair ⟨166,168⟩ (.inl rfl) rfl (.use (readAt "y" 166)) (.lit 2 ⟨167,168⟩))
    (by intro r h; cases h) ⟨2,⟨166,168⟩,rfl,by unfold Syntax.Inside; decide⟩ (.finish (by decide))
  have body := aliasThen 163 ⟨1,⟨164,165⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  refine ⟨_,.cons (.literal 143 12) ?_ (.cons (.read 153) ?_ (.cons (.sequence body ?_) ?_
    (.cons (.read 181) ?_ (.nil _)))),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem alias_return_control :
    ∃ w, Arms 143 aliasReturn w ∧ ∃ src t, Valid (model aliasReturn) "demo" src ∧
      Corresponds (model aliasReturn) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 12,.int 9,.int 11,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 12,.int 9223372036854775806,.int 9223372036854775806],true) := by
  obtain ⟨w,a,_⟩ := alias_return_arms
  have good : observed (model aliasReturn) 7 ([12,9,11,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775804
    [12,9223372036854775806,9223372036854775806] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- The guard at 175 uses y. The last legal return reads x at 225. -/
def finalBody := [setInt "y" 173 175 (Witness.ref "x" 174),belowFive "y" 175,
  Levels.shadow 208 1,belowFive "x" 211,Levels.shadow 215 9223372036854775804]
def finalReturnAt (pos hi : Nat) :=
  [result 143 12,readX 153,readX 163,blockAt ⟨173,hi⟩ (finalBody,readX pos)]

theorem final_return_arms {pos hi} (start : 218 ≤ pos) (room : pos+10 < hi) (stop : hi ≤ 230) :
    ∃ w, Arms 143 (finalReturnAt pos hi) w ∧ w.names =
      [(⟨pos+7,pos+8⟩,"x"),(⟨216,217⟩,"x"),(⟨211,212⟩,"x"),(⟨209,210⟩,"x"),
        (⟨175,176⟩,"y"),(⟨174,175⟩,"x"),(⟨170,171⟩,"x"),(⟨160,161⟩,"x")] := by
  have last := shiftThen (pos := pos) (lo := 213) "x" 215 9223372036854775804 (by decide)
    ⟨2,⟨216,218⟩,rfl,by unfold Syntax.Inside; dsimp; omega⟩ (.finish start)
  have inner := StatementsAt.check (lo := 211) (stmt := ⟨211,213⟩)
    (.compare ⟨211,213⟩ (.inl rfl) (.use (readAt "x" 211)) (.lit 5 ⟨212,213⟩))
    ⟨2,⟨211,213⟩,rfl,by unfold Syntax.Inside; dsimp; omega⟩ last
  have shadow := shiftThen (lo := 177) "x" 208 1 (by decide)
    ⟨2,⟨209,211⟩,rfl,by unfold Syntax.Inside; dsimp; omega⟩ inner
  have outer := StatementsAt.check (lo := 175) (stmt := ⟨175,177⟩)
    (.compare ⟨175,177⟩ (.inl rfl) (.use (readAt "y" 175)) (.lit 5 ⟨176,177⟩))
    ⟨2,⟨175,177⟩,rfl,by unfold Syntax.Inside; dsimp; omega⟩ shadow
  have body := aliasThen 173 ⟨1,⟨174,175⟩,rfl,by unfold Syntax.Inside; dsimp; omega⟩ outer
  refine ⟨_,.cons (.literal 143 12) ?_ (.cons (.read 153) ?_ (.cons (.read 163) ?_
    (.cons (.sequence body room) ⟨Nat.le_refl 173,show 173 < hi by omega,stop⟩ (.nil _)))),rfl⟩
  all_goals unfold Syntax.Inside; decide

theorem final_return_control :
    ∃ w, Arms 143 (finalReturnAt 218 229) w ∧ ∃ src t, Valid (model (finalReturnAt 218 229)) "demo" src ∧
      Corresponds (model (finalReturnAt 218 229)) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 0) t.model.M.next =
        ([.int 12,.int 2,.int 2,.int 9223372036854775807],false) ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 12,.int 3,.int 3],true) ∧
      t.model.M.evA (targetEnv 2) t.model.M.next = ([.int 12,.int 4,.int 4],false) := by
  obtain ⟨w,a,_⟩ := final_return_arms (pos := 218) (hi := 229) (by decide) (by decide) (by decide)
  have good : observed (model (finalReturnAt 218 229)) 0 ([12,2,2,9223372036854775807].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 1 [12,3,3] true ?_,
    atInput v c 2 [12,4,4] false ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The arm grammar alone allows the outer endpoint. Independent
validity requires the final child to end before the closing delimiter. -/
theorem final_return_rejected :
    (∃ w, Arms 143 (finalReturnAt 219 230) w) ∧
    ¬ ∃ src, Valid (model (finalReturnAt 219 230)) "demo" src := by
  obtain ⟨w,a,_⟩ := final_return_arms (pos := 219) (hi := 230) (by decide) (by decide) (by decide)
  refine ⟨⟨w,a⟩,?_⟩
  rintro ⟨src,v⟩
  have bad : wellFormed (model (finalReturnAt 219 230)) = false := by decide +kernel
  have ok := v.2.1
  simp [bad] at ok

end ChoiceList
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
