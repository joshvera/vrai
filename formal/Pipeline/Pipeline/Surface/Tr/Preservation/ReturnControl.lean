import Pipeline.Surface.Tr.Preservation.Placement

/-! # Experimental #249, local returns at fixed and variable sites -/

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

def captureBody :=
  [setInt "y" 144 147 (Levels.shift 144 1),Levels.shadow 147 2]

def enumChildren (a b : String) := [readName b 151,blockAt ⟨161,175⟩
    ([setInt a 161 164 (.mk (.binary .add (Witness.ref a 162) (.mk (.int 4) ⟨163,164⟩)) ⟨162,164⟩)],
      readName a 164),readName a 175,result 185 12]

def enumReturn (a b last : String) := [anyAt ⟨143,208⟩ [blockAt ⟨144,197⟩
  ([setInt a 144 147 (Levels.shift 144 1),setInt b 147 150 (Levels.shift 147 2)],
    anyAt ⟨150,196⟩ (enumChildren a b)),readName last 197],readX 208]

def shadowChildren := enumChildren "y" "x"
def shadowReturn := [anyAt ⟨143,208⟩ [blockAt ⟨144,197⟩
  (captureBody,anyAt ⟨150,196⟩ shadowChildren),readX 197],readX 208]

def longReturn (z : String) := [readX 143,blockAt ⟨153,190⟩
  ([.let_ (.mk (.path (Witness.path "old" 153)) ⟨153,156⟩) none (Levels.shift 155 1) ⟨153,158⟩,
    Levels.shadow 158 4],readName z 177),readX 190]

private theorem oneByte {z : String} (size : z.utf8ByteSize = 1) : LocalName z := by
  refine ⟨by omega,?_⟩
  rintro rfl
  contradiction

/-- Use the same shape for ordinary names, constructor shadows and the
unbound sibling control. Arms alone does not imply visibility at 197. -/
theorem enum_return_arms (a b last : String) (ha : a.utf8ByteSize = 1)
    (hb : b.utf8ByteSize = 1) (hl : last.utf8ByteSize = 1)
    (loc : Syntax.Located ⟨161,164⟩
      (.mk (.binary .add (Witness.ref a 162) (.mk (.int 4) ⟨163,164⟩)) ⟨162,164⟩)) :
    ∃ w, Arms 143 (enumReturn a b last) w ∧ w.names =
      [(⟨215,216⟩,"x"),(nameSpan last 197,last),(nameSpan a 175,a),(nameSpan a 164,a),
        (⟨162,162+a.utf8ByteSize⟩,a),(nameSpan b 151,b),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  have ok := oneByte ha
  have shadow := Leaf.named (lo := 161) (pos := 164) (hi := 175) a ok
    (.bind (p := ⟨161,161+a.utf8ByteSize⟩) (pat := ⟨161,162⟩) (stmt := ⟨161,164⟩)
      (Witness.ident a 161) ok.2
      (.pair ⟨162,164⟩ (.inl rfl) rfl (.use (readAt a 162)) (.lit 4 ⟨163,164⟩))
      (by intro r h; cases h) loc (.finish (Nat.le_refl _))) (by unfold nameEnd; omega)
  obtain ⟨_,tree⟩ := Levels.shift_tree 144 1
  obtain ⟨_,other⟩ := Levels.shift_tree 147 2
  refine ⟨_,.cons (.direct ⟨143,208⟩ (.after ⟨150,196⟩
    (.cons (.localRead b 151 (oneByte hb)) ?_ ?_ (.cons shadow ?_ ?_
      (.cons (.localRead a 175 ok) ?_ ?_ (.cons (.literal 185 12) ?_ ?_ (.nil _ _)))))
    (.bind (p := ⟨144,144+a.utf8ByteSize⟩) (pat := ⟨144,145⟩) (stmt := ⟨144,147⟩)
      (Witness.ident a 144) ok.2 tree (by intro r h; cases h)
      ⟨2,⟨145,147⟩,rfl,by unfold Syntax.Inside; decide⟩
      (.bind (p := ⟨147,147+b.utf8ByteSize⟩) (pat := ⟨147,148⟩) (stmt := ⟨147,150⟩)
        (Witness.ident b 147) (oneByte hb).2 other (by intro r h; cases h)
        ⟨2,⟨148,150⟩,rfl,by unfold Syntax.Inside; decide⟩ (.finish ?_)))
    ?_ ?_ ?_ (.cons (.localRead last 197 (oneByte hl)) ?_ ?_ (.nil _ _))))
    ?_ (.cons (.read 208) ?_ (.nil _)),by
      simp [Writes.thenWrite,Writes.mark,visits,readAt,Witness.ident,LocalRef.name,LocalRef.names,ha]
      split <;> rfl⟩
  all_goals simp only [Syntax.Inside,blockAt,anyAt,readName,readX,Witness.ret,Expr.sp,nameEnd,
    result,ha,hb,hl] <;> decide

/-- The inner initializer reads the inherited y. Its result shadows y
only until the next alternative. Both enclosing x values survive. -/
theorem shadow_return_arms : ∃ w, Arms 143 shadowReturn w ∧ w.names =
    [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨182,183⟩,"y"),(⟨171,172⟩,"y"),
      (⟨162,163⟩,"y"),(⟨158,159⟩,"x"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] :=
  enum_return_arms "y" "x" "x" rfl rfl rfl ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩

theorem shadow_return_control :
    ∃ w, Arms 143 shadowReturn w ∧ ∃ src t, Valid (model shadowReturn) "demo" src ∧
      Corresponds (model shadowReturn) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 11,.int 14,.int 10,.int 12,.int 9,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775801) t.model.M.next =
        ([.int 9223372036854775805,.int 9223372036854775804,.int 12,.int 9223372036854775803,
          .int 9223372036854775803],true) := by
  obtain ⟨w,a,_⟩ := shadow_return_arms
  have good : observed (model shadowReturn) 7 ([11,14,10,12,9,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775801
    [9223372036854775805,9223372036854775804,12,9223372036854775803,9223372036854775803] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- The middle arm reads all three bytes of old. The later x binding
must evaluate even though it contributes no value to the return. -/
theorem long_return_arms : ∃ w, Arms 143 (longReturn "old") w ∧ w.names =
    [(⟨197,198⟩,"x"),(⟨184,187⟩,"old"),(⟨159,160⟩,"x"),(⟨156,157⟩,"x"),(⟨150,151⟩,"x")] := by
  obtain ⟨_,tree⟩ := Levels.shift_tree 155 1
  refine ⟨_,.cons (.read 143) ?_ (.cons (.named (lo := 153) (pos := 177) (hi := 190)
    "old" (by unfold LocalName; decide)
    (.bind (p := ⟨153,156⟩) (pat := ⟨153,156⟩) (stmt := ⟨153,158⟩) (Witness.ident "old" 153)
      (by decide) tree (by intro r h; cases h) ⟨2,⟨156,158⟩,rfl,by unfold Syntax.Inside; decide⟩
      (.shift 4 (.finish ?_))) ?_) ?_ (.cons (.read 190) ?_ (.nil _))),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem long_return_control :
    ∃ w, Arms 143 (longReturn "old") w ∧ ∃ src t, Valid (model (longReturn "old")) "demo" src ∧
      Corresponds (model (longReturn "old")) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 9,.int 10,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775802) t.model.M.next =
        ([.int 9223372036854775804,.int 9223372036854775804],true) := by
  obtain ⟨w,a,_⟩ := long_return_arms
  have good : observed (model (longReturn "old")) 7 ([9,10,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775802
    [9223372036854775804,9223372036854775804] true ?_⟩
  rw [observed_iff]; decide +kernel

theorem unbound_return_rejected :
    wellFormed (model (longReturn "new")) = true ∧
    ¬ ∃ src, Valid (model (longReturn "new")) "demo" src := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨src,v⟩
  have bad : bounded (model (longReturn "new")) "demo" = none := by decide +kernel
  have ok := bounded_iff.mpr v
  rw [bad] at ok
  contradiction

/-- Both constructors occur as direct reads and as the shadowed return.
At MAX−6 only the inner result disappears. The original local is
still available to the next sibling. -/
theorem enum_return_control {a b : String}
    (pair : (a = "A" ∧ b = "B") ∨ (a = "B" ∧ b = "A")) :
    ∃ w, Arms 143 (enumReturn a b "x") w ∧ ∃ src t, Valid (model (enumReturn a b "x")) "demo" src ∧
      Corresponds (model (enumReturn a b "x")) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 11,.int 14,.int 10,.int 12,.int 9,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775801) t.model.M.next =
        ([.int 9223372036854775805,.int 9223372036854775804,.int 12,.int 9223372036854775803,
          .int 9223372036854775803],true) := by
  obtain ⟨w,arms⟩ : ∃ w, Arms 143 (enumReturn a b "x") w := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (enum_return_arms "A" "B" "x" rfl rfl rfl
        ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩).imp (fun _ h => h.1)
    · exact (enum_return_arms "B" "A" "x" rfl rfl rfl
        ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩).imp (fun _ h => h.1)
  have good : observed (model (enumReturn a b "x")) 7 ([11,14,10,12,9,9].map (row "n"),false) := by
    rw [observed_iff]
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted arms v).2.2.2
  refine ⟨w,arms,src,t,v,c,c.outcome hit,atInput v c 9223372036854775801
    [9223372036854775805,9223372036854775804,12,9223372036854775803,9223372036854775803] true ?_⟩
  rw [observed_iff]
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

/-- The prefix has ended at 197. A is now a tag, even with an integer
expectation. Changing just the field type admits that same expression. -/
theorem constructor_fallback :
    let env : Env := [("x",.int),("self",.state)]
    let s : Schema := ⟨"S",[("E",["A","B"])],[("n",.int)]⟩
    env.lookup "A" = none ∧
    resolveValue s env (Witness.path "A" 204) (some .int) = some (.tag "E") ∧
    (expr s true 2 env true (some .state) (readName "A" 197)).isSome = false ∧
    (expr {s with fields := [("n",.tag "E")]} true 2 env true (some .state)
      (readName "A" 197)).isSome = true := by decide +kernel

theorem enum_return_rejected :
    (∃ w, Arms 143 (enumReturn "A" "B" "A") w) ∧
    wellFormed (model (enumReturn "A" "B" "A")) = true ∧
    ¬ ∃ src, Valid (model (enumReturn "A" "B" "A")) "demo" src := by
  obtain ⟨w,arms,_⟩ := enum_return_arms "A" "B" "A" rfl rfl rfl
    ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩
  refine ⟨⟨w,arms⟩,by decide +kernel,?_⟩
  rintro ⟨src,v⟩
  have bad : Fragment.read (model (enumReturn "A" "B" "A")) "demo" = none := by decide +kernel
  have ok := v.1
  rw [bad] at ok
  contradiction

theorem return_boundaries :
    ¬ LocalName "self" ∧ ¬ Unambiguous (Witness.ref "A" 162) ∧
      ¬ Unambiguous (Witness.ref "B" 162) := by
  refine ⟨by unfold LocalName; decide,fun bare => ?_,fun bare => ?_⟩
  · exact (bare (readAt "A" 162) rfl).2.1 rfl
  · exact (bare (readAt "B" 162) rfl).2.2 rfl

end ChoiceList
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
