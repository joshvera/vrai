import Pipeline.Surface.Tr.Preservation.ChoiceSyntax
import Pipeline.Surface.Tr.Preservation.Placement

/-! # Experimental #249, local returns at fixed and variable sites -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

def setInt (x : String) (lo hi : Nat) (e : SExpr) : SStmt :=
  .let_ (.mk (.path (Witness.path x lo)) ⟨lo,lo+1⟩) none e ⟨lo,hi⟩

def readAt (x : String) (lo : Nat) : LocalRef :=
  ⟨Witness.ident x lo,(Witness.ident x lo).span,(Witness.ident x lo).span⟩

namespace ChoiceList

theorem atInput {name : String} {g src ps t} (v : Valid g name src) (c : Corresponds g src ps t name)
    (n : Int) (ns : List Int) (err : Bool) (seen : observed g n (ns.map (row "n"),err) name) :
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

private theorem long_return_seen : observed (model (longReturn "old")) 7
    ([9,10,9].map (row "n"),false) := by
  rw [observed_iff]; decide +kernel

/-- The middle arm reads all three bytes of old. The later x binding
must evaluate even though it contributes no value to the return. -/
theorem long_return_arms : ∃ w, Arms 143 (longReturn "old") w ∧ w.names =
    [(⟨197,198⟩,"x"),(⟨184,187⟩,"old"),(⟨159,160⟩,"x"),(⟨156,157⟩,"x"),(⟨150,151⟩,"x")] := by
  obtain ⟨_,v,_⟩ := long_return_seen
  obtain ⟨_,arms,_,_,_⟩ := Supported.accepted (.ofSyntax rfl) v
  exact ⟨_,arms,rfl⟩

theorem long_return_control :
    ∃ w, Arms 143 (longReturn "old") w ∧ ∃ src t, Valid (model (longReturn "old")) "demo" src ∧
      Corresponds (model (longReturn "old")) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 9,.int 10,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775802) t.model.M.next =
        ([.int 9223372036854775804,.int 9223372036854775804],true) := by
  obtain ⟨w,a,_⟩ := long_return_arms
  obtain ⟨src,v,hit⟩ := long_return_seen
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

/-- Both trees have the same return shape at 197. The enclosing bindings
have ended there, so the sibling's A resolves to a constructor. -/
theorem choice_enum_control :
    let scan := choiceTrace true [("x",.int),("self",.state)] 15
    (scan (enumReturn "A" "B" "x")).isSome = true ∧
    (scan (enumReturn "A" "B" "A")).isSome = true ∧
    wellFormed (model (enumReturn "A" "B" "A")) = true ∧
    ¬ ∃ src, Valid (model (enumReturn "A" "B" "A")) "demo" src :=
  ⟨rfl,rfl,enum_return_rejected.2⟩

theorem return_boundaries :
    ¬ LocalName "self" ∧ ¬ Unambiguous (Witness.ref "A" 162) ∧
      ¬ Unambiguous (Witness.ref "B" 162) := by
  refine ⟨by unfold LocalName; decide,fun bare => ?_,fun bare => ?_⟩
  · exact (bare (readAt "A" 162) rfl).2.1 rfl
  · exact (bare (readAt "B" 162) rfl).2.2 rfl

def guardedSite (stop : Nat) (ss : List SStmt) :=
  [readX 143,blockAt ⟨153,stop⟩ (ss,readName "B" 163),readX 174]

def inheritedSite (outer inner pos : Nat) (ss : List SStmt) :=
  [anyAt ⟨143,pos+44⟩ [blockAt ⟨144,outer⟩
    ([setInt "A" 144 147 (Levels.shift 144 1),setInt "B" 147 150 (Levels.shift 147 2)],
      anyAt ⟨150,pos+32⟩ [readName "B" 151,blockAt ⟨161,inner⟩ (ss,readName "A" pos),
        readName "A" (pos+11),result (pos+21) 12]),readX (pos+33)],readX (pos+44)]

def guardedCopyAt (stop : Nat) := guardedSite stop
  [setInt "A" 153 156 (Levels.shift 153 1),belowFive "A" 156,
    setInt "B" 158 160 (Witness.ref "A" 159),setInt "A" 160 163 (Levels.shift 160 5)]

def guardedCopy := guardedCopyAt 174

def inheritedCopyAt (outer inner : Nat) := inheritedSite outer inner 164
  [setInt "A" 161 164 (Witness.ref "B" 162)]

def inheritedCopy := inheritedCopyAt 197 175

def unusedTag (z : String) := [blockAt ⟨143,156⟩
  ([setInt "A" 143 145 (Witness.ref "A" 144)],readName z 145)]

private theorem copy_inputs {req : InputFile} {es src} (v : Valid (modelFor req es) req.key src) :
    ∀ e ∈ es, InputIn src.layout [("x",.int),("self",.state)] 0 15 e :=
  (inputs v).2.2.2

theorem guarded_site {req : InputFile} {stop ss src out f} (v : Valid (modelFor req (guardedSite stop ss)) req.key src)
    (pre : IntegerPrefix src.layout 14 [("x",.int),("self",.state)] out ss f) :
    173 < stop ∧ ∃ w, Alternatives (guardedSite stop ss) w ∧ w.names =
      [(⟨181,182⟩,"x")] ++ (f (nameResult "B" 163)).names ++ [(⟨150,151⟩,"x")] := by
  obtain ⟨⟨room,_⟩,_,alt⟩ := Supported.atRoot
    (.read 143 (.named "B" (oneByte rfl) pre (.read 174 .nil))) v
  exact ⟨room,_,alt rfl,rfl⟩

theorem inherited_site {req : InputFile} {outer inner pos ss src out f}
    (v : Valid (modelFor req (inheritedSite outer inner pos ss)) req.key src)
    (pre : IntegerPrefix src.layout 11 [("B",.int),("A",.int),("x",.int),("self",.state)] out ss f) :
    pos+32 < outer ∧ nameEnd "A" pos < inner ∧
      ∃ w, Alternatives (inheritedSite outer inner pos ss) w ∧ w.names =
        [(nameSpan "x" (pos+44),"x"),(nameSpan "x" (pos+33),"x"),(nameSpan "A" (pos+11),"A")] ++
        (f (nameResult "A" pos)).names ++ [(⟨158,159⟩,"B"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  obtain ⟨⟨⟨room,⟨child,_⟩,_⟩,_⟩,_,alt⟩ := Supported.atRoot
    (.fork ⟨143,pos+44⟩
      (.after ⟨150,pos+32⟩
        (.ofSyntax rfl)
        (.leaf (.localRead "B" 151 (oneByte rfl))
          (.named "A" (oneByte rfl) pre
            (.leaf (.localRead "A" (pos+11) (oneByte rfl))
              (.leaf (.literal (pos+21) 12) .nil))))
        (.leaf (.read (pos+33)) .nil)) (.read (pos+44) .nil)) v
  refine ⟨room,child,_,alt rfl,?_⟩
  simp only [Writes.thenWrite,localResult,xNames,nameResult,nameSpan,id,
    List.nil_append,List.cons_append,List.append_assoc]
  <;> rfl

/-- The callers supply only the recognized syntax and independent validity.
The two sites start with different scopes and consume different depth budgets. -/
theorem guarded_syntax {req : InputFile} {stop ss src out f} (v : Valid (modelFor req (guardedSite stop ss)) req.key src)
    (ok : prefixTrace [("x",.int),("self",.state)] ss = some (out,f)) :
    173 < stop ∧ ∃ w, Arms 143 (guardedSite stop ss) w ∧ w.names =
      [(⟨181,182⟩,"x")] ++ (f (nameResult "B" 163)).names ++ [(⟨150,151⟩,"x")] ∧
      Resolved (name := req.key) (modelFor req (guardedSite stop ss)) src (w.types ++ sumWrites) w.names := by
  obtain ⟨room,w,shape,names⟩ := guarded_site v (.ofSyntax ok)
  obtain ⟨arms,_,_,res⟩ := shape.accepted v
  exact ⟨room,w,arms,names,res⟩

theorem inherited_syntax {req : InputFile} {outer inner pos ss src out f}
    (v : Valid (modelFor req (inheritedSite outer inner pos ss)) req.key src)
    (ok : prefixTrace [("B",.int),("A",.int),("x",.int),("self",.state)] ss = some (out,f)) :
    pos+32 < outer ∧ nameEnd "A" pos < inner ∧
      ∃ w, Arms 143 (inheritedSite outer inner pos ss) w ∧ w.names =
        [(nameSpan "x" (pos+44),"x"),(nameSpan "x" (pos+33),"x"),(nameSpan "A" (pos+11),"A")] ++
        (f (nameResult "A" pos)).names ++ [(⟨158,159⟩,"B"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] ∧
        Resolved (name := req.key) (modelFor req (inheritedSite outer inner pos ss)) src (w.types ++ sumWrites) w.names := by
  obtain ⟨room,child,w,shape,names⟩ := inherited_site v (.ofSyntax ok)
  obtain ⟨arms,_,_,res⟩ := shape.accepted v
  exact ⟨room,child,w,arms,names,res⟩

/-- The child reads the new x. The following sibling reads the incoming
x even when the shift overflows before the choice is reached. -/
def forkCopies (z : String) :=
  [blockAt ⟨143,161⟩ ([setInt "A" 143 146 (Levels.shift 143 1),
    setInt "x" 146 148 (Witness.ref z 147)],anyAt ⟨148,160⟩ [readX 149]),readX 161]

theorem fork_copies {req : InputFile} {src} (v : Valid (modelFor req (forkCopies "A")) req.key src) :
    Resolved (name := req.key) (modelFor req (forkCopies "A")) src
      (returned 161 ++ returned 149 ++ [(⟨147,148⟩,.number)] ++ (Levels.shiftWrites 143).types ++ sumWrites)
      [(⟨168,169⟩,"x"),(⟨156,157⟩,"x"),(⟨147,148⟩,"A"),(⟨144,145⟩,"x")] := by
  obtain ⟨_,_,_,res⟩ := Supported.resolved
    (.after ⟨148,160⟩
      (.ofSyntax rfl)
      (.leaf (.read 149) .nil) (.leaf (.read 161) .nil)) v
  exact res

theorem fork_copies_control :
    observed (model (forkCopies "A")) 7 ([10,9].map (row "n"),false) ∧
    observed (model (forkCopies "x")) 7 ([9,9].map (row "n"),false) ∧
    observed (model (forkCopies "A")) 9223372036854775805 ([row "n" 9223372036854775807],true) ∧
    wellFormed (model (forkCopies "B")) = true ∧
    ¬ ∃ src, Valid (model (forkCopies "B")) "demo" src := by
  refine ⟨?_,?_,?_,by decide +kernel,?_⟩
  · rw [observed_iff]; decide +kernel
  · rw [observed_iff]; decide +kernel
  · rw [observed_iff]; decide +kernel
  · rintro ⟨_,v⟩
    have bad : Fragment.read (model (forkCopies "B")) "demo" = none := by decide +kernel
    have ok := v.1
    rw [bad] at ok
    contradiction

/-- The closing bytes are conclusions of source validity. Keep the
same lexical evidence and exact name writes at every admissible stop. -/
theorem guarded_copy_at {req : InputFile} {stop src} (v : Valid (modelFor req (guardedCopyAt stop)) req.key src) :
    173 < stop ∧ ∃ w, Alternatives (guardedCopyAt stop) w ∧ w.names =
    [(⟨181,182⟩,"x"),(⟨170,171⟩,"B"),(⟨161,162⟩,"x"),(⟨159,160⟩,"A"),
      (⟨156,157⟩,"A"),(⟨154,155⟩,"x"),(⟨150,151⟩,"x")] := by
  exact guarded_site v (.ofSyntax rfl)

theorem inherited_copy_at {req : InputFile} {outer inner src}
    (v : Valid (modelFor req (inheritedCopyAt outer inner)) req.key src) :
    196 < outer ∧ 174 < inner ∧ ∃ w, Alternatives (inheritedCopyAt outer inner) w ∧ w.names =
    [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨182,183⟩,"A"),(⟨171,172⟩,"A"),
      (⟨162,163⟩,"B"),(⟨158,159⟩,"B"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  exact inherited_site v (.ofSyntax rfl)

theorem copy_room_control :
    (¬ ∃ src, Valid (model (guardedCopyAt 173)) "demo" src) ∧
    (¬ ∃ src, Valid (model (inheritedCopyAt 196 175)) "demo" src) ∧
    (¬ ∃ src, Valid (model (inheritedCopyAt 197 174)) "demo" src) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,v⟩
    exact Nat.lt_irrefl _ (guarded_copy_at v).1
  · rintro ⟨_,v⟩
    exact Nat.lt_irrefl _ (inherited_copy_at v).1
  · rintro ⟨_,v⟩
    exact Nat.lt_irrefl _ (inherited_copy_at v).2.1

private theorem guarded_seen : observed (model guardedCopy) 0 ([2,3,2].map (row "n"),false) := by
  rw [observed_iff]; decide +kernel

theorem guarded_copy_shape : ∃ w, Alternatives guardedCopy w ∧ w.names =
    [(⟨181,182⟩,"x"),(⟨170,171⟩,"B"),(⟨161,162⟩,"x"),(⟨159,160⟩,"A"),
      (⟨156,157⟩,"A"),(⟨154,155⟩,"x"),(⟨150,151⟩,"x")] := by
  obtain ⟨_,v,_⟩ := guarded_seen
  exact (guarded_copy_at v).2

theorem guarded_copy_arms : ∃ w, Arms 143 guardedCopy w ∧ w.names =
    [(⟨181,182⟩,"x"),(⟨170,171⟩,"B"),(⟨161,162⟩,"x"),(⟨159,160⟩,"A"),
      (⟨156,157⟩,"A"),(⟨154,155⟩,"x"),(⟨150,151⟩,"x")] := by
  obtain ⟨w,shape,names⟩ := guarded_copy_shape
  obtain ⟨_,v,_⟩ := guarded_seen
  exact ⟨w,shape.place (root_ranges v),names⟩

private theorem inherited_seen : observed (model inheritedCopy) 7 ([11,11,10,12,9,9].map (row "n"),false) := by
  rw [observed_iff]; decide +kernel

theorem inherited_copy_shape : ∃ w, Alternatives inheritedCopy w ∧ w.names =
    [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨182,183⟩,"A"),(⟨171,172⟩,"A"),
      (⟨162,163⟩,"B"),(⟨158,159⟩,"B"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  obtain ⟨_,v,_⟩ := inherited_seen
  exact (inherited_copy_at v).2.2

theorem inherited_copy_arms : ∃ w, Arms 143 inheritedCopy w ∧ w.names =
    [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨182,183⟩,"A"),(⟨171,172⟩,"A"),
      (⟨162,163⟩,"B"),(⟨158,159⟩,"B"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  obtain ⟨w,shape,names⟩ := inherited_copy_shape
  obtain ⟨_,v,_⟩ := inherited_seen
  exact ⟨w,shape.place (root_ranges v),names⟩

/-- The name being declared cannot justify its own initializer.
An unused constructor is valid, but returning it as an integer is not. -/
theorem bare_fallback :
    ¬ Initializer ["x"] (Witness.ref "A" 144) ∧
    ¬ Initializer ["self"] (Witness.ref "self" 144) ∧
    resolveValue ⟨"S",[("E",["A","B"])],[("n",.int)]⟩ [("x",.int),("self",.state)]
      (Witness.path "A" 144) none = some (.tag "E") ∧
    observed (model (unusedTag "x")) 7 ([row "n" 9],false) ∧
    wellFormed (model (unusedTag "A")) = true ∧
    ¬ ∃ src, Valid (model (unusedTag "A")) "demo" src := by
  refine ⟨?_,?_,by decide +kernel,by rw [observed_iff]; decide +kernel,by decide +kernel,?_⟩
  · rintro (old | ⟨⟨id,p,q⟩,eq,_,mem⟩)
    · exact (old (readAt "A" 144) rfl).2.1 rfl
    · cases eq
      change "A" ∈ ["x"] at mem
      simp at mem
  · rintro (old | ⟨⟨id,p,q⟩,eq,ne,_⟩)
    · exact (old (readAt "self" 144) rfl).1 rfl
    · cases eq
      exact ne rfl
  · rintro ⟨src,v⟩
    have bad : Fragment.read (model (unusedTag "A")) "demo" = none := by decide +kernel
    have ok := v.1
    rw [bad] at ok
    contradiction

/-- A later A hides the constructor. Even a valid return of A then
says nothing about the first binding's integer type. -/
def hiddenCopy (name : String) :=
  [blockAt ⟨143,160⟩ ([setInt "A" 143 145 (Witness.ref "A" 144),
    setInt name 145 148 (Levels.shift 145 1)],readName "A" 148),readX 160]

theorem shadowed_fallback :
    ¬ Unshadowed "A" [setInt "A" 145 148 (Levels.shift 145 1)] ∧
    ∃ src, Valid (model (hiddenCopy "A")) "demo" src ∧
      successors src (row "n" 7) = ([10,9].map (row "n"),false) ∧
      ¬ ∃ t, expr src.layout true 14 [("x",.int),("self",.state)] false none
        (Witness.ref "A" 144) = some t ∧ t.ty = .int := by
  constructor
  · intro h
    cases h with
    | bind other _ => exact other rfl
  · have seen : observed (model (hiddenCopy "A")) 7 ([10,9].map (row "n"),false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,out⟩ := seen
    refine ⟨src,v,out,?_⟩
    rintro ⟨_,run,ty⟩
    have hit := integer_path (readAt "A" 144) run ty
    contradiction

/-- The second B reads the first B across a guard. -/
def guardedCopies := guardedSite 174
  [setInt "A" 153 156 (Levels.shift 153 1),setInt "B" 156 158 (Witness.ref "A" 157),
    belowFive "B" 158,setInt "B" 160 163 (Witness.ref "B" 161)]

/-- Shadowing B after the first copy leaves A unchanged. The last
initializer reads this inner A. Its sibling must read the outer A. -/
def inheritedCopies := inheritedSite 200 178 167
  [setInt "A" 161 163 (Witness.ref "B" 162),setInt "B" 163 165 (Witness.ref "x" 164),
    setInt "A" 165 167 (Witness.ref "A" 166)]

theorem guarded_copies {req : InputFile} {src} (v : Valid (modelFor req guardedCopies) req.key src) :
    ∃ w, Arms 143 guardedCopies w ∧ w.names =
      [(⟨181,182⟩,"x"),(⟨170,171⟩,"B"),(⟨161,162⟩,"B"),(⟨158,159⟩,"B"),
       (⟨157,158⟩,"A"),(⟨154,155⟩,"x"),(⟨150,151⟩,"x")] ∧
      Resolved (name := req.key) (modelFor req guardedCopies) src (w.types ++ sumWrites) w.names := by
  obtain ⟨_,arms,_,_,res⟩ := Supported.accepted (.ofSyntax rfl) v
  exact ⟨_,arms,rfl,res⟩

theorem inherited_copies {req : InputFile} {src} (v : Valid (modelFor req inheritedCopies) req.key src) :
    ∃ w, Arms 143 inheritedCopies w ∧ w.names =
      [(⟨218,219⟩,"x"),(⟨207,208⟩,"x"),(⟨185,186⟩,"A"),(⟨174,175⟩,"A"),(⟨166,167⟩,"A"),
       (⟨164,165⟩,"x"),(⟨162,163⟩,"B"),(⟨158,159⟩,"B"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] ∧
      Resolved (name := req.key) (modelFor req inheritedCopies) src (w.types ++ sumWrites) w.names := by
  obtain ⟨_,arms,_,_,res⟩ := Supported.accepted (.ofSyntax rfl) v
  exact ⟨_,arms,rfl,res⟩

theorem copies_control :
    observed (model guardedCopies) 0 ([2,3,2].map (row "n"),false) ∧
    observed (model guardedCopies) 2 ([4,4].map (row "n"),false) ∧
    observed (model inheritedCopies) 7 ([11,11,10,12,9,9].map (row "n"),false) ∧
    observed (model inheritedCopies) 9223372036854775804
      ([9223372036854775806,9223372036854775806].map (row "n"),true) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The first A is a tag, even though the final A is an integer.
Checking only the name visible at the end would miss this occurrence. -/
theorem hidden_not_integer :
    ∃ src, Valid (model (hiddenCopy "A")) "demo" src ∧
      ¬ ∃ out f, IntegerPrefix src.layout 14 [("x",.int),("self",.state)] out
        [setInt "A" 143 145 (Witness.ref "A" 144),setInt "A" 145 148 (Levels.shift 145 1)] f := by
  obtain ⟨src,v,_,bad⟩ := shadowed_fallback.2
  refine ⟨src,v,?_⟩
  rintro ⟨_,_,pre⟩
  obtain ⟨t,run,_⟩ := (copy_inputs v _ (.head _)).source_loop.bind
  cases pre with
  | bind _ _ _ integer _ => exact bad ⟨t,run,integer t run⟩

/-- Keep the overwritten initializer fixed. Only a visible integer A
justifies the copy. An older integer behind a tag must not count. -/
theorem prefix_scope_control :
    let env : Env := [("x",.int),("self",.state)]
    let ss := [setInt "A" 143 145 (Witness.ref "A" 144),setInt "A" 145 148 (Levels.shift 145 1)]
    (∃ src, Valid (model (hiddenCopy "A")) "demo" src ∧
      successors src (row "n" 7) = ([10,9].map (row "n"),false)) ∧
    prefixTrace env ss = none ∧
    (prefixTrace (("A",.int)::env) ss).isSome = true ∧
    prefixTrace (("A",.tag "E")::("A",.int)::env) ss = none ∧
    prefixTrace env [setInt "A" 143 148 (Witness.ref "self" 144)] = none ∧
    prefixTrace env [setInt "self" 143 148 (Witness.ref "x" 147)] = none := by
  obtain ⟨src,v,seen,_⟩ := shadowed_fallback.2
  exact ⟨⟨src,v,seen⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- Copy before the second A shadows the first. At MAX−3 the guard
disables the suffix, at MAX−2 the first shift itself fails. -/
theorem guarded_copy_control :
    ∃ w, Arms 143 guardedCopy w ∧ ∃ src t, Valid (model guardedCopy) "demo" src ∧
      Corresponds (model guardedCopy) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 2,.int 3,.int 2],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 9223372036854775806,.int 9223372036854775806],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 9223372036854775807,.int 9223372036854775807],true) := by
  obtain ⟨w,shape,_⟩ := guarded_copy_shape
  obtain ⟨src,v,hit⟩ := guarded_seen
  obtain ⟨a,_,_,_,t,c⟩ := shape.accepted v
  refine ⟨w,a,src,t,v,c,c.outcome hit,
    atInput v c 9223372036854775804 [9223372036854775806,9223372036854775806] false ?_,
    atInput v c 9223372036854775805 [9223372036854775807,9223372036854775807] true ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The nested A copies B. Its sibling sees the enclosing A again.
Failure while computing B removes only the enclosing block. -/
theorem inherited_copy_control :
    ∃ w, Arms 143 inheritedCopy w ∧ ∃ src t, Valid (model inheritedCopy) "demo" src ∧
      Corresponds (model inheritedCopy) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 11,.int 11,.int 10,.int 12,.int 9,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 9223372036854775806,.int 9223372036854775806],true) := by
  obtain ⟨w,shape,_⟩ := inherited_copy_shape
  obtain ⟨src,v,hit⟩ := inherited_seen
  obtain ⟨a,_,_,_,t,c⟩ := shape.accepted v
  refine ⟨w,a,src,t,v,c,c.outcome hit,
    atInput v c 9223372036854775804 [9223372036854775806,9223372036854775806] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- The endpoint at 230 passes the legacy shape and source typing
checks. The parent still needs a closing byte after the last arm. -/
theorem endpoint_control :
    (∃ w, Arms 143 [readX 220] w) ∧
    (Fragment.read (model [readX 220]) "demo").isSome = true ∧
    (¬ ∃ src, Valid (model [readX 220]) "demo" src) ∧
    (∃ (w : Writes) (src : Source), Valid (model [readX 219]) "demo" src ∧
      Resolved (model [readX 219]) src (w.types ++ sumWrites) w.names) := by
  refine ⟨⟨_,.cons (.read 220) (by unfold Syntax.Inside; decide) (.nil _)⟩,by decide +kernel,?_,?_⟩
  · rintro ⟨src,v⟩
    have strict : 230 < 230 := (root_placed v _ (.head _)).2.2
    exact Nat.lt_irrefl _ strict
  · have good : observed (model [readX 219]) 7 ([row "n" 9],false) := by
      rw [observed_iff]; decide +kernel
    obtain ⟨src,v,_⟩ := good
    have shape := Arms.cons (lo := 143) (.read 219) (by unfold Syntax.Inside; decide) (.nil _)
    exact ⟨_,src,v,(accepted shape v).2.2⟩

def tower : Nat → SExpr
  | 0 => readX 160
  | n+1 => anyAt ⟨159-n,171+n⟩ [tower n]

private theorem tower_branches (n : Nat) :
    Branches ["x"] [tower n] ((localResult 160).thenWrite ⟨[],[]⟩) := by
  induction n with
  | zero => exact .cons (.read 160) .nil
  | succ n ih =>
    simpa [tower,Writes.thenWrite] using Branches.fork ⟨159-n,171+n⟩ ih .nil

/-- The root can have depth twelve. One extra wrapper remains
well-formed and readable but exceeds the independent file depth. -/
theorem choice_depth_control :
    (∃ (w : Writes) (src : Source), Arms 143 [tower 9] w ∧ Valid (model [tower 9]) "demo" src ∧
      Resolved (model [tower 9]) src (w.types ++ sumWrites) w.names) ∧
    wellFormed (model [tower 10]) = true ∧
    ((Fragment.read (model [tower 10]) "demo").map (·.size.depth)) = some 17 ∧
    (bounded (model [tower 10]) "demo").isNone = true := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have good : observed (model [tower 9]) 7 ([row "n" 9],false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,_⟩ := good
  have shape := Alternatives.choice ⟨151,179⟩ (tower_branches 8) .nil
  obtain ⟨arms,_,_,resolved⟩ := shape.accepted v
  exact ⟨_,src,arms,v,resolved⟩

def readPair (nested : Bool) (a b : Nat) :=
  let es := [readX a,readX b]
  if nested then [anyAt ⟨143,165⟩ es] else es

/-- Syntax alone admits both orders. A successful walk requires the
first read to finish before or at the start of the second, even when
both are individually inside their parent. -/
theorem read_pair_order (nested : Bool) (a b : Nat) :
    (∃ w, Alternatives (readPair nested a b) w) ∧
    (∀ src, Valid (model (readPair nested a b)) "demo" src → a+10 ≤ b) := by
  constructor
  · cases nested
    · exact ⟨_,.cons (.read a) (.cons (.read b) .nil)⟩
    · exact ⟨_,.choice ⟨143,165⟩ (.cons (.read a) (.cons (.read b) .nil)) .nil⟩
  intro src valid
  have root := root_ranges valid
  cases nested
  · exact (List.pairwise_cons.mp root.2).1 _ (.head _)
  · have child : Syntax.Located ⟨142,230⟩ (anyAt ⟨143,165⟩ [readX a,readX b]) :=
      (root.1 _ (.head _)).1
    exact (List.pairwise_cons.mp (choice_ranges child).2).1 _ (.head _)

theorem read_pair_control (nested : Bool) :
    (∃ (w : Writes) (src : Source), Valid (model (readPair nested 144 154)) "demo" src ∧
      Resolved (model (readPair nested 144 154)) src (w.types ++ sumWrites) w.names) ∧
    (¬ ∃ src, Valid (model (readPair nested 144 153)) "demo" src) ∧
    (¬ ∃ src, Valid (model (readPair nested 154 144)) "demo" src) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨w,shape⟩ := (read_pair_order nested 144 154).1
    have good : observed (model (readPair nested 144 154)) 7 ([9,9].map (row "n"),false) := by
      rw [observed_iff]
      cases nested <;> decide +kernel
    obtain ⟨src,v,_⟩ := good
    exact ⟨w,src,v,(shape.accepted v).2.2.2⟩
  · rintro ⟨src,v⟩
    have := (read_pair_order nested 144 153).2 src v
    omega
  · rintro ⟨src,v⟩
    have := (read_pair_order nested 154 144).2 src v
    omega

end ChoiceList
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
