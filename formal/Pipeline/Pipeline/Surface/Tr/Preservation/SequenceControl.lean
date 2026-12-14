import Pipeline.Surface.Tr.Preservation.ReturnControl

/-!
# Experimental #249, one more strict binding changes the error

The third update returns the new x at MAX. The fourth update shadows y,
which the return does not read, but its initializer must still fail.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

theorem Series.take {ss lo w} (shape : Series ss lo w) (i : Nat) :
    ∃ v, Series (ss.take i) lo v := by
  induction ss generalizing lo w i with
  | nil => exact ⟨⟨returned 168,letNames⟩,by simp [Series]⟩
  | cons a ss ih =>
    cases i with
    | zero => exact ⟨⟨returned 168,letNames⟩,by simp [Series]⟩
    | succ i =>
      obtain ⟨x,p,pat,stmt,e,u,flat,n,_,rfl,src,tree,bare,loc,tail,rfl⟩ := shape
      obtain ⟨v,rest⟩ := ih tail i
      exact ⟨u.thenWrite v,x,p,pat,stmt,e,u,flat,n,v,rfl,src,tree,bare,loc,rest,rfl⟩

def updates : List SStmt := [
  setInt "y" 143 149 (.mk (.binary .add (Witness.ref "x" 145) (.mk (.int 1) ⟨148,149⟩)) ⟨145,149⟩),
  setInt "z" 149 153 (Witness.ref "y" 152),
  setInt "x" 153 160 (.mk (.binary .add (Witness.ref "x" 155) (Witness.ref "z" 159)) ⟨155,160⟩),
  setInt "y" 160 168 (.mk (.binary .add (Witness.ref "x" 163) (.mk (.int 1) ⟨167,168⟩)) ⟨163,168⟩)]

theorem updates_series : ∃ w, Series updates 143 w ∧ w.names =
    [(⟨175,176⟩,"x"),(⟨163,164⟩,"x"),(⟨159,160⟩,"z"),(⟨155,156⟩,"x"),
      (⟨152,153⟩,"y"),(⟨145,146⟩,"x")] := by
  have alias : Unambiguous (Witness.ref "y" 152) := by
    rintro ⟨u,p,s⟩ eq
    cases eq
    decide
  have cons {e w flat n ss v lo} (x : String) (a b : Nat) (ne : x ≠ "self")
      (tree : Operand e w flat n) (bare : Unambiguous e) (loc : Syntax.Located ⟨lo,168⟩ e)
      (rest : Series ss e.sp.hi v) : Series (setInt x a b e :: ss) lo (w.thenWrite v) :=
    ⟨_,_,_,_,_,_,_,_,_,rfl,ne,tree,bare,loc,rest,rfl⟩
  have done : Series [] 168 ⟨returned 168,letNames⟩ := rfl
  have last := cons (lo := 160) "y" 160 168 (by decide)
    (.pair ⟨163,168⟩ (.inl rfl) rfl (.use (readAt "x" 163)) (.lit 1 ⟨167,168⟩))
    (by intro r h; cases h) ⟨2,⟨163,168⟩,rfl,by unfold Syntax.Inside; decide⟩ done
  have shadow := cons (lo := 153) "x" 153 160 (by decide)
    (.pair ⟨155,160⟩ (.inl rfl) rfl (.use (readAt "x" 155)) (.use (readAt "z" 159)))
    (by intro r h; cases h) ⟨2,⟨155,160⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  have copy := cons (lo := 149) "z" 149 153 (by decide) (.use (readAt "y" 152))
    alias ⟨1,⟨152,153⟩,rfl,by unfold Syntax.Inside; decide⟩ shadow
  have first := cons (lo := 143) "y" 143 149 (by decide)
    (.pair ⟨145,149⟩ (.inl rfl) rfl (.use (readAt "x" 145)) (.lit 1 ⟨148,149⟩))
    (by intro r h; cases h) ⟨2,⟨145,149⟩,rfl,by unfold Syntax.Inside; decide⟩ copy
  exact ⟨_,first,rfl⟩

def prefixChoice (i : Nat) := graph [] (withSiblings (firstLet :: updates.take i))

theorem prefix_outcome {i n err} {ns : List Int}
    (obs : observed (prefixChoice i) n (ns.map (row "n"),err)) :
    ∃ src w t, Valid (prefixChoice i) "demo" src ∧ Series (updates.take i) 143 w ∧
      Corresponds (prefixChoice i) src (siblings ++ (w.types ++ sumWrites)) t ∧
      t.model.M.evA (targetEnv n) t.model.M.next = (ns.map TypedTLA.Val.int,err) := by
  obtain ⟨src,v,out⟩ := obs
  obtain ⟨_,shape,_⟩ := updates_series
  obtain ⟨w,part⟩ := shape.take i
  obtain ⟨t,c⟩ := (series_choice_accepted part v).2
  exact ⟨src,w,t,v,part,c,c.outcome out⟩

theorem prefix_control :
    ∃ src w t, Valid (prefixChoice 3) "demo" src ∧ Series (updates.take 3) 143 w ∧
      Corresponds (prefixChoice 3) src (siblings ++ (w.types ++ sumWrites)) t ∧
      t.model.M.evA (targetEnv 4611686018427387901) t.model.M.next =
        ([.int 9223372036854775807,.int 1,.int 2,.int 1],false) := by
  apply prefix_outcome (i := 3) (ns := [9223372036854775807,1,2,1])
    (n := 4611686018427387901) (err := false)
  rw [observed_iff]
  decide +kernel

theorem series_control :
    ∃ src w t, Valid (prefixChoice 4) "demo" src ∧ Series (updates.take 4) 143 w ∧
      Corresponds (prefixChoice 4) src (siblings ++ (w.types ++ sumWrites)) t ∧
      t.model.M.evA (targetEnv 4611686018427387901) t.model.M.next =
        ([.int 1,.int 2,.int 1],true) ∧
      ¬ Same "n" (successors src (row "n" 4611686018427387901)) ([.int 1,.int 2,.int 1],false) := by
  have obs : observed (prefixChoice 4) 4611686018427387901 ([1,2,1].map (row "n"),true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,w,t,v,shape,c,out⟩ := prefix_outcome obs
  refine ⟨src,w,t,v,shape,c,out,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
  obtain ⟨_,_,_,error⟩ := agree 4611686018427387901
  rw [out] at error
  exact fun ⟨_,_,_,lost⟩ => Bool.noConfusion (show true = false from error.symm.trans lost)

/-- An inner x must neither leak to its sibling nor be ignored by the
inner return. Overflow in the final unused y leaves the sibling enabled. -/
theorem lexical_control :
    ∃ src w t, Valid (lexicalGraph updates) "demo" src ∧ Series updates 143 w ∧
      Corresponds (lexicalGraph updates) src ((returned 185 ++ w.types) ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 19,.int 9],false) ∧
      t.model.M.evA (targetEnv 4611686018427387901) t.model.M.next =
        ([.int 4611686018427387903],true) ∧
      ¬ Same "n" (successors src (row "n" 7)) ([.int 19,.int 19],false) ∧
      ¬ Same "n" (successors src (row "n" 7)) ([.int 9,.int 9],false) ∧
      ¬ Same "n" (successors src (row "n" 4611686018427387901))
        ([.int 4611686018427387903],false) := by
  have normal : observed (lexicalGraph updates) 7 ([19,9].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have failure : observed (lexicalGraph updates) 4611686018427387901
      ([4611686018427387903].map (row "n"),true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,good⟩ := normal
  obtain ⟨_,u,bad⟩ := failure
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  obtain ⟨w,shape,_⟩ := updates_series
  obtain ⟨t,c⟩ := (lexical_accepted shape v).2
  refine ⟨src,w,t,v,shape,c,c.outcome good,c.outcome bad,?_,?_,by rw [bad]; simp [Same]⟩
  all_goals
    rw [good]
    rintro ⟨ns,rows,vals,_⟩
    have eq : [19,9] = ns := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
    simp [← eq] at vals

namespace Levels

def bottom := [setInt "x" 155 163 (.mk (.binary .add (Witness.ref "x" 158)
  (.mk (.int 4) ⟨162,163⟩)) ⟨158,163⟩)]

theorem bottom_series : ∃ w, Series bottom 151 w := by
  have tree := Operand.pair ⟨158,163⟩ (.inl rfl) rfl (.use (readAt "x" 158)) (.lit 4 ⟨162,163⟩)
  have done : Series [] 163 ⟨returned 168,letNames⟩ := rfl
  exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,by decide,tree,(by intro r h; cases h),
    ⟨2,⟨158,163⟩,rfl,by unfold Syntax.Inside; decide⟩,done,rfl⟩

/-- Reach the source depth bound. On success each return observes a
different x. When the second shift fails both enclosing siblings survive. -/
theorem control :
    ∃ src w t, Valid (model [1,2] bottom) "demo" src ∧ Series bottom 151 w ∧
      Corresponds (model [1,2] bottom) src ((writes [1,2] w).types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 16,.int 12,.int 10,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 9223372036854775807,.int 9223372036854775806],true) ∧
      ¬ Same "n" (successors src (row "n" 7)) ([.int 16,.int 12,.int 12,.int 9],false) ∧
      ¬ Same "n" (successors src (row "n" 9223372036854775804))
        ([.int 9223372036854775807,.int 9223372036854775806],false) := by
  have normal : observed (model [1,2] bottom) 7 ([16,12,10,9].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have failure : observed (model [1,2] bottom) 9223372036854775804
      ([9223372036854775807,9223372036854775806].map (row "n"),true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,good⟩ := normal
  obtain ⟨_,u,bad⟩ := failure
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  obtain ⟨w,shape⟩ := bottom_series
  obtain ⟨t,c⟩ := (accepted (qs := [1,2]) shape v).2.2
  refine ⟨src,w,t,v,shape,c,c.outcome good,c.outcome bad,?_,by rw [bad]; simp [Same]⟩
  rw [good]
  rintro ⟨ns,rows,vals,_⟩
  have eq : [16,12,10,9] = ns := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
  simp [← eq] at vals

end Levels

theorem Series.earlier {ss lo w start} (shape : Series ss lo w) (before : start ≤ lo) :
    Series ss start w := by
  cases ss with
  | nil => exact shape
  | cons a ss =>
    obtain ⟨x,p,pat,stmt,e,u,flat,n,v,eq,ne,tree,bare,⟨d,sp,hit,l,h,r⟩,tail,out⟩ := shape
    exact ⟨x,p,pat,stmt,e,u,flat,n,v,eq,ne,tree,bare,
      ⟨d,sp,hit,Nat.le_trans before l,h,r⟩,tail,out⟩

namespace ChoiceList

def decrement : SExpr := .mk (.binary .sub (Witness.ref "x" 195)
  (.mk (.int 4) ⟨199,200⟩)) ⟨195,200⟩

def sample := [blockAt ⟨143,181⟩ (Levels.body 143 Levels.bottom []),readX 182,
  compute 193 201 decrement,result 212 9]

theorem sample_arms : ∃ w, Arms 143 sample w := by
  obtain ⟨_,shape⟩ := Levels.bottom_series
  have tree := Operand.pair ⟨195,200⟩ (.inr rfl) rfl (.use (readAt "x" 195)) (.lit 4 ⟨199,200⟩)
  have third := Arm.bind (lo := 193) (pos := 201) tree (by intro r h; cases h)
    ⟨2,⟨195,200⟩,rfl,by unfold Syntax.Inside; decide⟩
  exact ⟨_,.cons (.nested [] (shape.earlier (by decide))) (by unfold Syntax.Inside; decide)
    (.cons (.read 182) (by unfold Syntax.Inside; decide)
      (.cons third (by unfold Syntax.Inside; decide)
        (.cons (.literal 212 9) (by unfold Syntax.Inside; decide) (.nil _))))⟩

/-- The direct read and literal coincide at 7. A set comparison could
lose the second 9. When the first arm overflows the other three still run. -/
theorem control :
    ∃ src w t, Valid (model sample) "demo" src ∧ Arms 143 sample w ∧
      Corresponds (model sample) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 13,.int 9,.int 5,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 9223372036854775807,.int 9223372036854775803,.int 9],true) ∧
      ¬ Same "n" (successors src (row "n" 7)) ([.int 13,.int 9,.int 5],false) ∧
      ¬ Same "n" (successors src (row "n" 7)) ([.int 13,.int 5,.int 9,.int 9],false) ∧
      ¬ Same "n" (successors src (row "n" 9223372036854775805))
        ([.int 9223372036854775807,.int 9223372036854775803,.int 9],false) := by
  have normal : observed (model sample) 7 ([13,9,5,9].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have failure : observed (model sample) 9223372036854775805
      ([9223372036854775807,9223372036854775803,9].map (row "n"),true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,good⟩ := normal
  obtain ⟨_,u,bad⟩ := failure
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  obtain ⟨w,shape⟩ := sample_arms
  obtain ⟨t,c⟩ := (accepted shape v).2.2.2
  refine ⟨src,w,t,v,shape,c,c.outcome good,c.outcome bad,?_,?_,by rw [bad]; simp [Same]⟩
  all_goals
    rw [good]
    rintro ⟨ns,rows,vals,_⟩
    have eq : [13,9,5,9] = ns := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
    simp [← eq] at vals

-- The last three positions before useX suffice for one strict x := x + 4.
def compact := [Levels.shadow 165 4]

def second := [compute 143 146 (.mk (.int 12) ⟨144,145⟩),
  nestedAt 157 compact [1,2],readX 214]

def third := [readX 143,readX 153,nestedAt 163 compact [],readX 182]

theorem compact_series : ∃ w, Series compact 165 w := by
  obtain ⟨_,tree⟩ := Levels.shift_tree 165 4
  have done : Series [] 168 ⟨returned 168,letNames⟩ := rfl
  exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,by decide,tree,(by intro r h; cases h),
    ⟨2,⟨166,168⟩,rfl,by unfold Syntax.Inside; decide⟩,done,rfl⟩

private theorem outcomes {es w} {ns ms : List Int} (shape : Arms 143 es w)
    (normal : observed (model es) 7 (ns.map (row "n"),false))
    (failure : observed (model es) 9223372036854775805 (ms.map (row "n"),true)) :
    ∃ src t, Valid (model es) "demo" src ∧ Corresponds (model es) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = (ns.map TypedTLA.Val.int,false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        (ms.map TypedTLA.Val.int,true) := by
  obtain ⟨src,v,good⟩ := normal
  obtain ⟨_,u,bad⟩ := failure
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr u))
  obtain ⟨t,c⟩ := (accepted shape v).2.2.2
  exact ⟨src,t,v,c,c.outcome good,c.outcome bad⟩

/-- The first arm shadows x. Both the nested arm and the last read
start from the outer value. An overflowing first shift spares both siblings. -/
theorem second_control :
    ∃ w, Arms 143 second w ∧ ∃ src t, Valid (model second) "demo" src ∧
      Corresponds (model second) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 12,.int 16,.int 12,.int 10,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 12,.int 9223372036854775807],true) := by
  obtain ⟨_,shape⟩ := compact_series
  have first := Arm.bind (lo := 143) (pos := 146) (.lit 12 ⟨144,145⟩)
    (by intro r h; cases h) ⟨1,⟨144,145⟩,rfl,by unfold Syntax.Inside; decide⟩
  have arms : ∃ w, Arms 143 second w := by
    refine ⟨_,.cons first ?_ (.cons (.series 157 [1,2] shape) ?_ (.cons (.read 214) ?_ (.nil _)))⟩
    all_goals unfold Syntax.Inside; decide
  obtain ⟨w,a⟩ := arms
  refine ⟨w,a,outcomes (ns := [12,16,12,10,9]) (ms := [12,9223372036854775807]) a ?_ ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- Two preceding returns fit. On error three equal states survive. -/
theorem third_control :
    ∃ w, Arms 143 third w ∧ ∃ src t, Valid (model third) "demo" src ∧
      Corresponds (model third) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 9,.int 9,.int 13,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 9223372036854775807,.int 9223372036854775807,.int 9223372036854775807],true) := by
  obtain ⟨_,shape⟩ := compact_series
  have arms : ∃ w, Arms 143 third w := by
    refine ⟨_,.cons (.read 143) ?_ (.cons (.read 153) ?_
      (.cons (.series 163 [] (shape.earlier (by decide))) ?_ (.cons (.read 182) ?_ (.nil _))))⟩
    all_goals unfold Syntax.Inside; decide
  obtain ⟨w,a⟩ := arms
  refine ⟨w,a,outcomes (ns := [9,9,13,9])
    (ms := [9223372036854775807,9223372036854775807,9223372036854775807]) a ?_ ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- A shadow, a guarded read, an unconditional read and a duplicate of
the first result. Only the second arm evaluates x + 1. -/
def guardedSiblings := [compute 143 146 (.mk (.int 12) ⟨144,145⟩),
  guardedRead 158 170 (.mk (.binary .lt (Levels.shift 159 1) (.mk (.int 10) ⟨164,166⟩)) ⟨160,166⟩),
  readX 182,result 193 12]

theorem guarded_control :
    ∃ w, Arms 143 guardedSiblings w ∧ ∃ src t, Valid (model guardedSiblings) "demo" src ∧
      Corresponds (model guardedSiblings) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 6) t.model.M.next = ([.int 12,.int 8,.int 8,.int 12],false) ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 12,.int 9,.int 12],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 12,.int 9223372036854775807,.int 12],true) := by
  have good : observed (model guardedSiblings) 6 ([12,8,8,12].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  have root := root_ranges v
  have first := Arm.bind (lo := 143) (pos := 146) (.lit 12 ⟨144,145⟩)
    (by intro r h; cases h) (compute_loc (root.1 _ (.head _)).1)
  obtain ⟨_,tree⟩ := Levels.shift_tree 159 1
  have gate := Arm.requireLt (lo := 158) (pos := 170)
    (.compare ⟨160,166⟩ (.inl rfl) tree (.lit 10 ⟨164,166⟩))
    (guarded_loc (root.1 _ (.tail _ (.head _))).1)
  have arms : ∃ w, Alternatives guardedSiblings w :=
    ⟨_,.cons first (.cons gate (.cons (.read 182) (.cons (.literal 193 12) .nil)))⟩
  obtain ⟨w,shape⟩ := arms
  obtain ⟨a,_,_,_,t,c⟩ := shape.accepted v
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 7 [12,9,12] false ?_,
    atInput v c 9223372036854775805 [12,9223372036854775807,12] true ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- Both initializers read x before shadowing it. The following sibling
must read the outer x even if the second initializer fails. -/
def suffixGuard : SExpr :=
  .mk (.binary .lt (.mk (.int 10) ⟨154,156⟩) (Levels.shift 156 1)) ⟨154,159⟩

def suffixSiblings := [result 143 15,
  guardedSeries 154 ⟨154,160⟩ suffixGuard [Levels.shadow 161 1,Levels.shadow 165 4],
  readX 182,result 193 15]

theorem suffix_arms : ∃ w, Arms 143 suffixSiblings w ∧ w.names =
    [(⟨189,190⟩,"x"),(⟨175,176⟩,"x"),(⟨166,167⟩,"x"),(⟨162,163⟩,"x"),(⟨157,158⟩,"x")] := by
  have push (a q lo) {ss v} (loc : Syntax.Located ⟨lo,168⟩ (Levels.shift a q))
      (rest : Series ss (a+3) v) :
      Series (Levels.shadow a q :: ss) lo ((Levels.shiftWrites a).thenWrite v) := by
    obtain ⟨_,tree⟩ := Levels.shift_tree a q
    exact ⟨_,_,_,_,_,_,_,_,_,rfl,by change "x" ≠ "self"; decide,tree,
      (by intro r h; cases h),loc,rest,rfl⟩
  have done : Series [] 168 ⟨returned 168,letNames⟩ := rfl
  have last := push 165 4 164 ⟨2,⟨166,168⟩,rfl,by unfold Syntax.Inside; decide⟩ done
  have both := push 161 1 159 ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  obtain ⟨_,tree⟩ := Levels.shift_tree 156 1
  have arm := Arm.requireSeries (lo := 154) (stmt := ⟨154,160⟩)
    (.compare ⟨154,159⟩ (.inl rfl) (.lit 10 ⟨154,156⟩) tree)
    ⟨3,⟨154,159⟩,rfl,by unfold Syntax.Inside; decide⟩ both
  refine ⟨_,.cons (.literal 143 15) ?_ (.cons arm ?_ (.cons (.read 182) ?_
    (.cons (.literal 193 15) ?_ (.nil _)))),rfl⟩
  all_goals unfold Syntax.Inside; decide

theorem suffix_control :
    ∃ w, Arms 143 suffixSiblings w ∧ ∃ src t, Valid (model suffixSiblings) "demo" src ∧
      Corresponds (model suffixSiblings) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 8) t.model.M.next = ([.int 15,.int 15,.int 10,.int 15],false) ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 15,.int 9,.int 15],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 15,.int 9223372036854775806,.int 15],true) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 15,.int 9223372036854775807,.int 15],true) := by
  obtain ⟨w,a,_⟩ := suffix_arms
  have good : observed (model suffixSiblings) 8 ([15,15,10,15].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 7 [15,9,15] false ?_,
    atInput v c 9223372036854775804 [15,9223372036854775806,15] true ?_,
    atInput v c 9223372036854775805 [15,9223372036854775807,15] true ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The guard compares y with a sum using the first shadow of x. The
return uses the second shadow. The next sibling reads the original x. -/
def preGuard : SExpr :=
  .mk (.binary .lt (Witness.ref "y" 160) (Levels.shift 160 1)) ⟨160,163⟩

def preBody := [setInt "y" 154 157 (.mk (.int 10) ⟨155,157⟩),Levels.shadow 157 2,
  .require preGuard ⟨160,164⟩,Levels.shadow 165 4]

def preSiblings := [result 143 14,blockAt ⟨154,181⟩ (preBody,useX),readX 182,result 193 14]

theorem pre_arms : ∃ w, Arms 143 preSiblings w ∧ w.names =
    [(⟨189,190⟩,"x"),(⟨175,176⟩,"x"),(⟨166,167⟩,"x"),(⟨161,162⟩,"x"),
      (⟨160,161⟩,"y"),(⟨158,159⟩,"x")] := by
  obtain ⟨_,post⟩ := Levels.shift_tree 165 4
  have done : Series [] 168 ⟨returned 168,letNames⟩ := rfl
  have last : Series [Levels.shadow 165 4] 163
      ((Levels.shiftWrites 165).thenWrite ⟨returned 168,letNames⟩) :=
    ⟨_,_,_,_,_,_,_,_,_,rfl,by decide,post,(by intro r h; cases h),
      ⟨2,⟨166,168⟩,rfl,by unfold Syntax.Inside; decide⟩,done,rfl⟩
  obtain ⟨_,rhs⟩ := Levels.shift_tree 160 1
  have gate := Guarded.test (lo := 160) (stmt := ⟨160,164⟩)
    (.compare ⟨160,163⟩ (.inl rfl) (.use (readAt "y" 160)) rhs)
    ⟨3,⟨160,163⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  obtain ⟨_,pre⟩ := Levels.shift_tree 157 2
  have shadow := Guarded.bind (lo := 157) (p := ⟨157,158⟩) (pat := ⟨157,158⟩)
    (stmt := ⟨157,160⟩) (Witness.ident "x" 157) (by decide) pre (by intro r h; cases h)
    ⟨2,⟨158,160⟩,rfl,by unfold Syntax.Inside; decide⟩ gate
  have start := Guarded.bind (lo := 154) (p := ⟨154,155⟩) (pat := ⟨154,155⟩)
    (stmt := ⟨154,157⟩) (Witness.ident "y" 154) (by decide) (.lit 10 ⟨155,157⟩)
    (by intro r h; cases h) ⟨1,⟨155,157⟩,rfl,by unfold Syntax.Inside; decide⟩ shadow
  refine ⟨_,.cons (.literal 143 14) ?_ (.cons (.prefixed start) ?_ (.cons (.read 182) ?_
    (.cons (.literal 193 14) ?_ (.nil _)))),rfl⟩
  all_goals unfold Syntax.Inside; decide

theorem pre_control :
    ∃ w, Arms 143 preSiblings w ∧ ∃ src t, Valid (model preSiblings) "demo" src ∧
      Corresponds (model preSiblings) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 6) t.model.M.next = ([.int 14,.int 14,.int 8,.int 14],false) ∧
      t.model.M.evA (targetEnv 5) t.model.M.next = ([.int 14,.int 7,.int 14],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 14,.int 9223372036854775806,.int 14],true) ∧
      t.model.M.evA (targetEnv 9223372036854775803) t.model.M.next =
        ([.int 14,.int 9223372036854775805,.int 14],true) ∧
      t.model.M.evA (targetEnv 9223372036854775800) t.model.M.next =
        ([.int 14,.int 9223372036854775802,.int 14],true) := by
  obtain ⟨w,a,_⟩ := pre_arms
  have good : observed (model preSiblings) 6 ([14,14,8,14].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 5 [14,7,14] false ?_,
    atInput v c 9223372036854775804 [14,9223372036854775806,14] true ?_,
    atInput v c 9223372036854775803 [14,9223372036854775805,14] true ?_,
    atInput v c 9223372036854775800 [14,9223372036854775802,14] true ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The first guard can skip an overflowing shadow. The second sees the
shadow and can skip a different overflow in the final binding. -/
def interleaved := [setInt "y" 154 156 (Witness.ref "x" 155),belowFive "y" 156,
  Levels.shadow 158 1,belowFive "x" 161,Levels.shadow 165 9223372036854775804]

def interleavedSiblings := [result 143 14,blockAt ⟨154,181⟩ (interleaved,useX),
  readX 182,result 193 14]

theorem interleaved_shape : ∃ w, Guarded interleaved 154 w ∧ w.names =
    [(⟨175,176⟩,"x"),(⟨166,167⟩,"x"),(⟨161,162⟩,"x"),(⟨159,160⟩,"x"),
      (⟨156,157⟩,"y"),(⟨155,156⟩,"x")] := by
  have done := Statements.finish (lo := 168) (by decide)
  obtain ⟨_,post⟩ := Levels.shift_tree 165 9223372036854775804
  have last := Statements.bind (lo := 163) (p := ⟨165,166⟩) (pat := ⟨165,166⟩)
    (stmt := ⟨165,168⟩) (Witness.ident "x" 165) (by decide) post (by intro r h; cases h)
    ⟨2,⟨166,168⟩,rfl,by unfold Syntax.Inside; decide⟩ done
  have inner := Statements.check (lo := 161) (stmt := ⟨161,163⟩)
    (.compare ⟨161,163⟩ (.inl rfl) (.use (readAt "x" 161)) (.lit 5 ⟨162,163⟩))
    ⟨2,⟨161,163⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  obtain ⟨_,pre⟩ := Levels.shift_tree 158 1
  have shadow := Statements.bind (lo := 158) (p := ⟨158,159⟩) (pat := ⟨158,159⟩)
    (stmt := ⟨158,161⟩) (Witness.ident "x" 158) (by decide) pre (by intro r h; cases h)
    ⟨2,⟨159,161⟩,rfl,by unfold Syntax.Inside; decide⟩ inner
  have outer := Statements.check (lo := 156) (stmt := ⟨156,158⟩)
    (.compare ⟨156,158⟩ (.inl rfl) (.use (readAt "y" 156)) (.lit 5 ⟨157,158⟩))
    ⟨2,⟨156,158⟩,rfl,by unfold Syntax.Inside; decide⟩ shadow
  have bare : Unambiguous (Witness.ref "x" 155) := by
    rintro ⟨u,p,s⟩ eq
    cases eq
    decide
  have start := Statements.bind (lo := 154) (p := ⟨154,155⟩) (pat := ⟨154,155⟩)
    (stmt := ⟨154,156⟩) (Witness.ident "y" 154) (by decide) (.use (readAt "x" 155))
    bare ⟨1,⟨155,156⟩,rfl,by unfold Syntax.Inside; decide⟩ outer
  exact ⟨_,start,rfl⟩

theorem interleaved_arms : ∃ w, Arms 143 interleavedSiblings w ∧ w.names =
    [(⟨189,190⟩,"x"),(⟨175,176⟩,"x"),(⟨166,167⟩,"x"),(⟨161,162⟩,"x"),
      (⟨159,160⟩,"x"),(⟨156,157⟩,"y"),(⟨155,156⟩,"x")] := by
  obtain ⟨w,start,names⟩ := interleaved_shape
  refine ⟨_,.cons (.literal 143 14) ?_ (.cons (.prefixed start) ?_ (.cons (.read 182) ?_
    (.cons (.literal 193 14) ?_ (.nil _)))),?_⟩
  all_goals try (unfold Syntax.Inside; decide)
  simp only [Writes.thenWrite,names]
  rfl

theorem interleaved_control :
    ∃ w, Arms 143 interleavedSiblings w ∧ ∃ src t, Valid (model interleavedSiblings) "demo" src ∧
      Corresponds (model interleavedSiblings) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 0) t.model.M.next =
        ([.int 14,.int 9223372036854775807,.int 2,.int 14],false) ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 14,.int 3,.int 14],true) ∧
      t.model.M.evA (targetEnv 2) t.model.M.next = ([.int 14,.int 4,.int 14],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 14,.int 9223372036854775807,.int 14],false) := by
  obtain ⟨w,a,_⟩ := interleaved_arms
  have good : observed (model interleavedSiblings) 0
      ([14,9223372036854775807,2,14].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 1 [14,3,14] true ?_,
    atInput v c 2 [14,4,14] false ?_,
    atInput v c 9223372036854775805 [14,9223372036854775807,14] false ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- Both enclosing scopes provide a sibling reading their own x.
The deepest comparison reads the x bound between the guards. -/
def nestedGuards := [nestedAt 146 interleaved [1,2],readX 217]

theorem nested_guards_arms : ∃ w, Arms 143 nestedGuards w ∧ w.names =
    [(⟨224,225⟩,"x"),(⟨208,209⟩,"x"),(⟨192,193⟩,"x"),(⟨175,176⟩,"x"),
      (⟨166,167⟩,"x"),(⟨161,162⟩,"x"),(⟨159,160⟩,"x"),(⟨156,157⟩,"y"),
      (⟨155,156⟩,"x"),(⟨151,152⟩,"x"),(⟨147,148⟩,"x")] := by
  obtain ⟨w,shape,names⟩ := interleaved_shape
  refine ⟨_,.cons (.guarded 146 [1,2] shape) ?_ (.cons (.read 217) ?_ (.nil _)),?_⟩
  · unfold Syntax.Inside; decide
  · unfold Syntax.Inside; decide
  · simp only [Levels.marks,Levels.arms,Writes.thenWrite,names]
    rfl

theorem nested_guards_control :
    ∃ w, Arms 143 nestedGuards w ∧ ∃ src t, Valid (model nestedGuards) "demo" src ∧
      Corresponds (model nestedGuards) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv (-3)) t.model.M.next =
        ([.int 9223372036854775807,.int 2,.int 0,.int (-1)],false) ∧
      t.model.M.evA (targetEnv (-2)) t.model.M.next = ([.int 3,.int 1,.int 0],true) ∧
      t.model.M.evA (targetEnv (-1)) t.model.M.next = ([.int 4,.int 2,.int 1],false) ∧
      t.model.M.evA (targetEnv 9223372036854775802) t.model.M.next =
        ([.int 9223372036854775807,.int 9223372036854775805,.int 9223372036854775804],false) := by
  obtain ⟨w,a,_⟩ := nested_guards_arms
  have good : observed (model nestedGuards) (-3)
      ([9223372036854775807,2,0,-1].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c (-2) [3,1,0] true ?_,
    atInput v c (-1) [4,2,1] false ?_,
    atInput v c 9223372036854775802 [9223372036854775807,9223372036854775805,9223372036854775804]
      false ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The binding of y is unused, so deleting it changes only executions
where its strict initializer fails. Both reads after the block use outer x. -/
def unusedBody := [Levels.shadow 161 4,setInt "y" 165 168 (Levels.shift 165 1)]
def strictChildren := [nestedAt 155 unusedBody [],readX 182,result 193 12]
def directStrict := [result 143 12,anyAt ⟨154,204⟩ strictChildren,readX 205]

theorem direct_strict_arms : ∃ w, Arms 143 directStrict w ∧ w.names =
    [(⟨212,213⟩,"x"),(⟨189,190⟩,"x"),(⟨175,176⟩,"x"),(⟨166,167⟩,"x"),(⟨162,163⟩,"x")] := by
  obtain ⟨_,x⟩ := Levels.shift_tree 161 4
  obtain ⟨_,y⟩ := Levels.shift_tree 165 1
  have last := Statements.bind (lo := 164) (p := ⟨165,166⟩) (pat := ⟨165,166⟩)
    (stmt := ⟨165,168⟩) (Witness.ident "y" 165) (by decide) y (by intro r h; cases h)
    ⟨2,⟨166,168⟩,rfl,by unfold Syntax.Inside; decide⟩ (.finish (by decide))
  have body := Statements.bind (lo := 155) (p := ⟨161,162⟩) (pat := ⟨161,162⟩)
    (stmt := ⟨161,164⟩) (Witness.ident "x" 161) (by decide) x (by intro r h; cases h)
    ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  refine ⟨_,.cons (.literal 143 12) ?_ (.cons (.direct ⟨154,204⟩
    (.cons (.levels 155 [] body) ?_ ?_ (.cons (.read 182) ?_ ?_
      (.cons (.literal 193 12) ?_ ?_ (.nil _ _))))) ?_ (.cons (.read 205) ?_ (.nil _))),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem direct_strict_control :
    ∃ w, Arms 143 directStrict w ∧ ∃ src t, Valid (model directStrict) "demo" src ∧
      Corresponds (model directStrict) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next =
        ([.int 12,.int 13,.int 9,.int 12,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775801) t.model.M.next =
        ([.int 12,.int 9223372036854775803,.int 12,.int 9223372036854775803],true) := by
  obtain ⟨w,a,_⟩ := direct_strict_arms
  have good : observed (model directStrict) 7 ([12,13,9,12,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775801
    [12,9223372036854775803,12,9223372036854775803] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- Three direct levels and one lexical shift exhaust the depth budget.
Two different siblings must retain identical outer reads. -/
def guardedChildren := [nestedAt 150 interleaved [1],readX 198]
def directGuarded :=
  [anyAt ⟨143,212⟩ [anyAt ⟨144,210⟩ [anyAt ⟨145,209⟩ guardedChildren]],readX 213]

theorem direct_guarded_arms : ∃ w, Arms 143 directGuarded w ∧ w.names =
    [(⟨220,221⟩,"x"),(⟨205,206⟩,"x"),(⟨192,193⟩,"x"),(⟨175,176⟩,"x"),
      (⟨166,167⟩,"x"),(⟨161,162⟩,"x"),(⟨159,160⟩,"x"),(⟨156,157⟩,"y"),
      (⟨155,156⟩,"x"),(⟨151,152⟩,"x")] := by
  obtain ⟨w,shape,names⟩ := interleaved_shape
  refine ⟨_,.cons (.direct ⟨143,212⟩ (.fork ⟨144,210⟩ (.fork ⟨145,209⟩
    (.cons (.levels 150 [1] shape) ?_ ?_ (.cons (.read 198) ?_ ?_ (.nil _ _)))
    ?_ ?_ (.nil _ _)) ?_ ?_ (.nil _ _))) ?_ (.cons (.read 213) ?_ (.nil _)),?_⟩
  all_goals try unfold Syntax.Inside
  all_goals try decide
  simp only [Levels.marks,Levels.arms,Writes.thenWrite,names]
  rfl

theorem direct_guarded_control :
    ∃ w, Arms 143 directGuarded w ∧ ∃ src t, Valid (model directGuarded) "demo" src ∧
      Corresponds (model directGuarded) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv (-1)) t.model.M.next =
        ([.int 9223372036854775807,.int 2,.int 1,.int 1],false) ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 3,.int 2,.int 2],true) ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 4,.int 3,.int 3],false) := by
  obtain ⟨w,a,_⟩ := direct_guarded_arms
  have good : observed (model directGuarded) (-1)
      ([9223372036854775807,2,1,1].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 0 [3,2,2] true ?_,
    atInput v c 1 [4,3,3] false ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The initializer reads the ambient x. Its shadow ends before the next two
siblings, even if the initializer overflows. -/
def leafComputations :=
  [result 143 4,anyAt ⟨154,215⟩ [readX 155,compute 173 176 (Levels.shift 173 4),
    result 188 4,readX 201],readX 216]

theorem compute_arms : ∃ w, Arms 143 leafComputations w ∧ w.names =
    [(⟨223,224⟩,"x"),(⟨208,209⟩,"x"),(⟨183,184⟩,"x"),(⟨174,175⟩,"x"),(⟨162,163⟩,"x")] := by
  obtain ⟨_,tree⟩ := Levels.shift_tree 173 4
  have bind := Leaf.bind (lo := 173) (pos := 176) tree (by intro r h; cases h)
    ⟨2,⟨174,176⟩,rfl,by unfold Syntax.Inside; decide⟩
  refine ⟨_,.cons (.literal 143 4) ?_ (.cons (.direct ⟨154,215⟩
    (.cons (.read 155) ?_ ?_ (.cons bind ?_ ?_ (.cons (.literal 188 4) ?_ ?_
      (.cons (.read 201) ?_ ?_ (.nil _ _)))))) ?_ (.cons (.read 216) ?_ (.nil _))),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem compute_control :
    ∃ w, Arms 143 leafComputations w ∧ ∃ src t, Valid (model leafComputations) "demo" src ∧
      Corresponds (model leafComputations) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next =
        ([.int 4,.int 9,.int 13,.int 4,.int 9,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775802) t.model.M.next =
        ([.int 4,.int 9223372036854775804,.int 4,.int 9223372036854775804,
          .int 9223372036854775804],true) := by
  obtain ⟨w,a,_⟩ := compute_arms
  have good : observed (model leafComputations) 7 ([4,9,13,4,9,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775802
    [4,9223372036854775804,4,9223372036854775804,9223372036854775804] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- Five choices deep, the test and its return both read the outer x,
independently of the preceding constant shadow. -/
def leafGateAt (limit : Int) := guardedRead 181 187
  (.mk (.binary .lt (Levels.shift 181 1) (.mk (.int limit) ⟨184,186⟩)) ⟨182,186⟩)
def leafGate := leafGateAt 10
def gateContext (child : SExpr) :=
  [anyAt ⟨143,215⟩ [compute 151 154 (.mk (.int 12) ⟨152,154⟩),
    anyAt ⟨166,203⟩ [result 167 5,child],readX 204],readX 216]
def gateAt (limit : Int) :=
  gateContext (anyAt ⟨178,202⟩ [anyAt ⟨179,201⟩ [anyAt ⟨180,200⟩ [leafGateAt limit]]])
def leafGuards := gateAt 10

private theorem gate_seen : observed (model leafGuards) 6 ([12,5,8,8,8].map (row "n"),false) := by
  rw [observed_iff]; decide +kernel

/-- Recognition is independent of the comparison threshold. At the two
blocks the prefix depths are 13 and 9 respectively. -/
theorem gate_at {limit src} (v : Valid (model (gateAt limit)) "demo" src) :
    ∃ w, Arms 143 (gateAt limit) w ∧ w.names =
      [(⟨223,224⟩,"x"),(⟨211,212⟩,"x"),(⟨194,195⟩,"x"),(⟨182,183⟩,"x"),(⟨161,162⟩,"x")] ∧
      Resolved (model (gateAt limit)) src (w.types ++ sumWrites) w.names := by
  obtain ⟨_,arms,_,_,res⟩ := Supported.accepted
    (.fork ⟨143,215⟩ (.returnX rfl (.fork ⟨166,203⟩
      (.leaf (.literal 167 5) (.fork ⟨178,202⟩ (.fork ⟨179,201⟩ (.fork ⟨180,200⟩
        (.returnX rfl .nil) .nil) .nil) .nil)) (.leaf (.read 204) .nil))) (.read 216 .nil)) v
  exact ⟨_,arms,rfl,res⟩

theorem gate_arms : ∃ w, Arms 143 leafGuards w ∧ w.names =
    [(⟨223,224⟩,"x"),(⟨211,212⟩,"x"),(⟨194,195⟩,"x"),(⟨182,183⟩,"x"),(⟨161,162⟩,"x")] := by
  obtain ⟨_,v,_⟩ := gate_seen
  obtain ⟨w,arms,names,_⟩ := gate_at v
  exact ⟨w,arms,names⟩

theorem gate_control :
    ∃ w, Arms 143 leafGuards w ∧ ∃ src t, Valid (model leafGuards) "demo" src ∧
      Corresponds (model leafGuards) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 6) t.model.M.next =
        ([.int 12,.int 5,.int 8,.int 8,.int 8],false) ∧
      t.model.M.evA (targetEnv 7) t.model.M.next =
        ([.int 12,.int 5,.int 9,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775805) t.model.M.next =
        ([.int 12,.int 5,.int 9223372036854775807,.int 9223372036854775807],true) := by
  obtain ⟨src,v,hit⟩ := gate_seen
  obtain ⟨w,a,_,_,t,c⟩ := gate_at v
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 7 [12,5,9,9] false ?_,
    atInput v c 9223372036854775805 [12,5,9223372036854775807,9223372036854775807] true ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The legacy resolution site 175 now reads y in the second initializer.
The two blocks return x at sites 157 and 184 respectively. -/
def twoSites :=
  [anyAt ⟨143,196⟩ [blockAt ⟨144,161⟩ ([Levels.shadow 144 4,Levels.shadow 147 1],readX 150),
    readX 161,blockAt ⟨171,188⟩ ([setInt "y" 171 174 (Levels.shift 171 1),
      setInt "x" 174 177 (.mk (.binary .add (Witness.ref "y" 175) (.mk (.int 2) ⟨176,177⟩))
        ⟨175,177⟩)],readX 177)],readX 196]

theorem two_sites_arms : ∃ w, Arms 143 twoSites w ∧ w.names =
    [(⟨203,204⟩,"x"),(⟨184,185⟩,"x"),(⟨175,176⟩,"y"),(⟨172,173⟩,"x"),
      (⟨168,169⟩,"x"),(⟨157,158⟩,"x"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  have left := shiftThen (pos := 150) (lo := 144) "x" 144 4 (by decide)
    ⟨2,⟨145,147⟩,rfl,by unfold Syntax.Inside; decide⟩
    (shiftThen "x" 147 1 (by decide)
      ⟨2,⟨148,150⟩,rfl,by unfold Syntax.Inside; decide⟩ (.finish (by decide)))
  have last := StatementsAt.bind (pos := 177) (lo := 174) (p := ⟨174,175⟩) (pat := ⟨174,175⟩)
    (stmt := ⟨174,177⟩) (Witness.ident "x" 174) (by decide)
    (.pair ⟨175,177⟩ (.inl rfl) rfl (.use (readAt "y" 175)) (.lit 2 ⟨176,177⟩))
    (by intro r h; cases h) ⟨2,⟨175,177⟩,rfl,by unfold Syntax.Inside; decide⟩ (.finish (by decide))
  have right := shiftThen (pos := 177) (lo := 171) "y" 171 1 (by decide)
    ⟨2,⟨172,174⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  refine ⟨_,.cons (.direct ⟨143,196⟩ (.cons (.sequence left ?_) ?_ ?_ (.cons (.read 161) ?_ ?_
    (.cons (.sequence right ?_) ?_ ?_ (.nil _ _))))) ?_ (.cons (.read 196) ?_ (.nil _)),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem two_sites_control :
    ∃ w, Arms 143 twoSites w ∧ ∃ src t, Valid (model twoSites) "demo" src ∧
      Corresponds (model twoSites) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 14,.int 9,.int 12,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775801) t.model.M.next =
        ([.int 9223372036854775803,.int 9223372036854775806,.int 9223372036854775803],true) := by
  obtain ⟨w,a,_⟩ := two_sites_arms
  have good : observed (model twoSites) 7 ([14,9,12,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775801
    [9223372036854775803,9223372036854775806,9223372036854775803] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- Shift the interleaved statements by 34 and exhaust the direct depth budget.
The second guard can suppress overflow in the last shadow. -/
def lateBody := [setInt "y" 188 190 (Witness.ref "x" 189),belowFive "y" 190,
  Levels.shadow 192 1,belowFive "x" 195,Levels.shadow 199 9223372036854775804]
def lateChildren := [result 149 14,readX 159,blockAt ⟨188,213⟩ (lateBody,readX 202),readX 213]
def lateSites :=
  [anyAt ⟨143,229⟩ [anyAt ⟨144,228⟩ [anyAt ⟨145,227⟩ [anyAt ⟨146,226⟩
    [anyAt ⟨147,225⟩ [anyAt ⟨148,224⟩ lateChildren]]]]]]

theorem late_sites_arms : ∃ w, Arms 143 lateSites w ∧ w.names =
    [(⟨220,221⟩,"x"),(⟨209,210⟩,"x"),(⟨200,201⟩,"x"),(⟨195,196⟩,"x"),
      (⟨193,194⟩,"x"),(⟨190,191⟩,"y"),(⟨189,190⟩,"x"),(⟨166,167⟩,"x")] := by
  have last := shiftThen (pos := 202) (lo := 197) "x" 199 9223372036854775804 (by decide)
    ⟨2,⟨200,202⟩,rfl,by unfold Syntax.Inside; decide⟩ (.finish (by decide))
  have inner := StatementsAt.check (pos := 202) (lo := 195) (stmt := ⟨195,197⟩)
    (.compare ⟨195,197⟩ (.inl rfl) (.use (readAt "x" 195)) (.lit 5 ⟨196,197⟩))
    ⟨2,⟨195,197⟩,rfl,by unfold Syntax.Inside; decide⟩ last
  have shadow := shiftThen (pos := 202) (lo := 192) "x" 192 1 (by decide)
    ⟨2,⟨193,195⟩,rfl,by unfold Syntax.Inside; decide⟩ inner
  have outer := StatementsAt.check (pos := 202) (lo := 190) (stmt := ⟨190,192⟩)
    (.compare ⟨190,192⟩ (.inl rfl) (.use (readAt "y" 190)) (.lit 5 ⟨191,192⟩))
    ⟨2,⟨190,192⟩,rfl,by unfold Syntax.Inside; decide⟩ shadow
  have bare : Unambiguous (Witness.ref "x" 189) := by
    rintro ⟨u,p,s⟩ eq
    cases eq
    decide
  have start := StatementsAt.bind (pos := 202) (lo := 188) (p := ⟨188,189⟩) (pat := ⟨188,189⟩)
    (stmt := ⟨188,190⟩) (Witness.ident "y" 188) (by decide) (.use (readAt "x" 189))
    bare ⟨1,⟨189,190⟩,rfl,by unfold Syntax.Inside; decide⟩ outer
  refine ⟨_,.cons (.direct ⟨143,229⟩ (.fork ⟨144,228⟩ (.fork ⟨145,227⟩ (.fork ⟨146,226⟩
    (.fork ⟨147,225⟩ (.fork ⟨148,224⟩ (.cons (.literal 149 14) ?_ ?_ (.cons (.read 159) ?_ ?_
      (.cons (.sequence start ?_) ?_ ?_ (.cons (.read 213) ?_ ?_ (.nil _ _)))))
    ?_ ?_ (.nil _ _)) ?_ ?_ (.nil _ _)) ?_ ?_ (.nil _ _)) ?_ ?_ (.nil _ _)) ?_ ?_ (.nil _ _)))
    ?_ (.nil _),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem late_sites_control :
    ∃ w, Arms 143 lateSites w ∧ ∃ src t, Valid (model lateSites) "demo" src ∧
      Corresponds (model lateSites) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 0) t.model.M.next =
        ([.int 14,.int 2,.int 9223372036854775807,.int 2],false) ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 14,.int 3,.int 3],true) ∧
      t.model.M.evA (targetEnv 2) t.model.M.next = ([.int 14,.int 4,.int 4],false) := by
  obtain ⟨w,a,_⟩ := late_sites_arms
  have good : observed (model lateSites) 0 ([14,2,9223372036854775807,2].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 1 [14,3,3] true ?_,
    atInput v c 2 [14,4,4] false ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- The inner compute reads captured y. The next read sees the prefix x,
and the last two reads see the original x. -/
def captureChildren := [readX 151,compute 161 164
    (.mk (.binary .add (Witness.ref "y" 162) (.mk (.int 4) ⟨163,164⟩)) ⟨162,164⟩),
    readX 175,result 185 12]
def captured := [anyAt ⟨143,208⟩ [blockAt ⟨144,197⟩
  (captureBody,anyAt ⟨150,196⟩ captureChildren),readX 197],readX 208]

theorem captured_arms : ∃ w, Arms 143 captured w ∧ w.names =
    [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨182,183⟩,"x"),(⟨171,172⟩,"x"),
      (⟨162,163⟩,"y"),(⟨158,159⟩,"x"),(⟨148,149⟩,"x"),(⟨145,146⟩,"x")] := by
  have useY := Leaf.bind (lo := 161) (pos := 164)
    (.pair ⟨162,164⟩ (.inl rfl) rfl (.use (readAt "y" 162)) (.lit 4 ⟨163,164⟩))
    (by intro r h; cases h) ⟨2,⟨162,164⟩,rfl,by unfold Syntax.Inside; decide⟩
  obtain ⟨_,tree⟩ := Levels.shift_tree 144 1
  refine ⟨_,.cons (.direct ⟨143,208⟩ (.after ⟨150,196⟩
    (.cons (.read 151) ?_ ?_ (.cons useY ?_ ?_ (.cons (.read 175) ?_ ?_
      (.cons (.literal 185 12) ?_ ?_ (.nil _ _)))))
    (.bind (p := ⟨144,145⟩) (pat := ⟨144,145⟩) (stmt := ⟨144,147⟩) (Witness.ident "y" 144)
      (by decide) tree (by intro r h; cases h) ⟨2,⟨145,147⟩,rfl,by unfold Syntax.Inside; decide⟩
      (.shift 2 (.finish ?_))) ?_ ?_ ?_ (.cons (.read 197) ?_ ?_ (.nil _ _))))
    ?_ (.cons (.read 208) ?_ (.nil _)),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem captured_control :
    ∃ w, Arms 143 captured w ∧ ∃ src t, Valid (model captured) "demo" src ∧
      Corresponds (model captured) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 11,.int 14,.int 11,.int 12,.int 9,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775801) t.model.M.next =
        ([.int 9223372036854775805,.int 9223372036854775805,.int 12,.int 9223372036854775803,
          .int 9223372036854775803],true) := by
  obtain ⟨w,a,_⟩ := captured_arms
  have good : observed (model captured) 7 ([11,14,11,12,9,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775801
    [9223372036854775805,9223372036854775805,12,9223372036854775803,9223372036854775803] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- At MAX−3 the prefix guard disables the choice. The sibling guard
must evaluate in the restored scope to avoid an overflow. -/
def guardedChildrenAt := [readX 162,compute 172 175 (Levels.shift 172 9223372036854775804),readX 186]
def tailSiblingAt (delta : Int) := guardedRead 203 208
  (.mk (.binary .lt (Levels.shift 203 delta) (.mk (.int 10) ⟨206,208⟩)) ⟨204,208⟩)
def tailSibling := tailSiblingAt 1
def guardedTailAt (delta : Int) := [readX 143,anyAt ⟨153,229⟩ [anyAt ⟨154,228⟩ [anyAt ⟨155,227⟩
  [blockAt ⟨156,203⟩ ([Levels.shadow 156 1,belowFive "x" 159],anyAt ⟨161,202⟩ guardedChildrenAt),
   tailSiblingAt delta]]]]
def guardedTail := guardedTailAt 1

private theorem guarded_tail_seen : observed (model guardedTail) 1 ([3,4,4,3].map (row "n"),true) := by
  rw [observed_iff]; decide +kernel

/-- Only the children inherit the shift before the choice. The sibling
guard starts again at prefix depth 11, after the compute at depth 9. -/
theorem guarded_tail_at {delta src} (v : Valid (model (guardedTailAt delta)) "demo" src) :
    ∃ w, Arms 143 (guardedTailAt delta) w ∧ w.names =
      [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨193,194⟩,"x"),(⟨182,183⟩,"x"),
        (⟨173,174⟩,"x"),(⟨169,170⟩,"x"),(⟨159,160⟩,"x"),(⟨157,158⟩,"x"),(⟨150,151⟩,"x")] ∧
      Resolved (model (guardedTailAt delta)) src (w.types ++ sumWrites) w.names := by
  obtain ⟨_,arms,_,_,res⟩ := Supported.accepted
    (.read 143 (.fork ⟨153,229⟩ (.fork ⟨154,228⟩ (.fork ⟨155,227⟩
      (.after ⟨161,202⟩ (.ofSyntax rfl)
        (.leaf (.read 162) (.returnX rfl (.leaf (.read 186) .nil)))
        (.returnX rfl .nil)) .nil) .nil) .nil)) v
  exact ⟨_,arms,rfl,res⟩

theorem guarded_tail_arms : ∃ w, Arms 143 guardedTail w ∧ w.names =
    [(⟨215,216⟩,"x"),(⟨204,205⟩,"x"),(⟨193,194⟩,"x"),(⟨182,183⟩,"x"),
      (⟨173,174⟩,"x"),(⟨169,170⟩,"x"),(⟨159,160⟩,"x"),(⟨157,158⟩,"x"),(⟨150,151⟩,"x")] := by
  obtain ⟨_,v,_⟩ := guarded_tail_seen
  obtain ⟨w,arms,names,_⟩ := guarded_tail_at v
  exact ⟨w,arms,names⟩

theorem guarded_tail_control :
    ∃ w, Arms 143 guardedTail w ∧ ∃ src t, Valid (model guardedTail) "demo" src ∧
      Corresponds (model guardedTail) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 3,.int 4,.int 4,.int 3],true) ∧
      t.model.M.evA (targetEnv 2) t.model.M.next = ([.int 4,.int 4],false) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next = ([.int 9223372036854775806],false) := by
  obtain ⟨src,v,hit⟩ := guarded_tail_seen
  obtain ⟨w,a,_,_,t,c⟩ := guarded_tail_at v
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 2 [4,4] false ?_,
    atInput v c 9223372036854775804 [9223372036854775806] false ?_⟩
  all_goals rw [observed_iff]; decide +kernel

/-- Increasing the threshold admits one more copy of 9. Increasing the
sibling increment instead changes only the error at MAX−3. Compare
gate_control and guarded_tail_control at the same two inputs. -/
theorem choice_literal_control :
    (∃ w, Arms 143 (gateAt 11) w ∧ ∃ src t, Valid (model (gateAt 11)) "demo" src ∧
      Corresponds (model (gateAt 11)) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 12,.int 5,.int 9,.int 9,.int 9],false)) ∧
    (∃ w, Arms 143 (guardedTailAt 2) w ∧ ∃ src t, Valid (model (guardedTailAt 2)) "demo" src ∧
      Corresponds (model (guardedTailAt 2)) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next = ([.int 9223372036854775806],true)) := by
  constructor
  · have seen : observed (model (gateAt 11)) 7 ([12,5,9,9,9].map (row "n"),false) := by
      rw [observed_iff]; decide +kernel
    obtain ⟨src,v,hit⟩ := seen
    obtain ⟨w,a,_,_,t,c⟩ := gate_at v
    exact ⟨w,a,src,t,v,c,c.outcome hit⟩
  · have seen : observed (model (guardedTailAt 2)) 9223372036854775804
        ([9223372036854775806].map (row "n"),true) := by
      rw [observed_iff]; decide +kernel
    obtain ⟨src,v,hit⟩ := seen
    obtain ⟨w,a,_,_,t,c⟩ := guarded_tail_at v
    exact ⟨w,a,src,t,v,c,c.outcome hit⟩

/-- Both shifts and the innermost return use the new path through
Arm.after, Direct.after and Leaf.sequence at the last legal start. -/
def overlap := [readX 143,nestedAt 160 [] [1,2],readX 213]

theorem overlap_arms : ∃ w, Arms 143 overlap w ∧ w.names =
    [(⟨220,221⟩,"x"),(⟨208,209⟩,"x"),(⟨192,193⟩,"x"),(⟨175,176⟩,"x"),
      (⟨165,166⟩,"x"),(⟨161,162⟩,"x"),(⟨150,151⟩,"x")] := by
  have leaf := Leaf.sequence (lo := 168) (pos := 168) (hi := 181) (.finish (by decide)) (by decide)
  refine ⟨_,.cons (.read 143) ?_ (.cons (.after ⟨163,212⟩
    (.after ⟨167,196⟩ (.cons leaf ?_ ?_ (.cons (.read 185) ?_ ?_ (.nil _ _)))
      (.shift 2 (.finish ?_)) ?_ ?_ ?_ (.cons (.read 201) ?_ ?_ (.nil _ _)))
    (.shift 1 (.finish ?_)) ?_) ?_ (.cons (.read 213) ?_ (.nil _))),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem overlap_control :
    ∃ w, Arms 143 overlap w ∧ ∃ src t, Valid (model overlap) "demo" src ∧
      Corresponds (model overlap) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 9,.int 12,.int 12,.int 10,.int 9],false) ∧
      t.model.M.evA (targetEnv 9223372036854775803) t.model.M.next =
        ([.int 9223372036854775805,.int 9223372036854775806,.int 9223372036854775805],true) := by
  obtain ⟨w,a,_⟩ := overlap_arms
  have good : observed (model overlap) 7 ([9,12,12,10,9].map (row "n"),false) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775803
    [9223372036854775805,9223372036854775806,9223372036854775805] true ?_⟩
  rw [observed_iff]; decide +kernel

/-- Capture y before the guard and shadow x only on success. At depth
16 there is no room to wrap this outer block in another choice. -/
def outerBody := [setInt "y" 154 157 (Levels.shift 154 1),belowFive "y" 157,Levels.shadow 159 2]
def outerChildren := [readX 163,anyAt ⟨173,205⟩ [anyAt ⟨174,204⟩ [anyAt ⟨175,203⟩
  [compute 176 179 (.mk (.binary .add (Witness.ref "y" 177)
    (.mk (.int 9223372036854775804) ⟨178,179⟩)) ⟨177,179⟩),readX 190]]],readX 205]
def outerBlock (ss : List SStmt) := blockAt ⟨154,217⟩ (ss,anyAt ⟨162,216⟩ outerChildren)
def outerCapture := [result 143 12,outerBlock outerBody,readX 218]

theorem outer_capture_arms : ∃ w, Arms 143 outerCapture w ∧ w.names =
    [(⟨225,226⟩,"x"),(⟨212,213⟩,"x"),(⟨197,198⟩,"x"),(⟨186,187⟩,"x"),
      (⟨177,178⟩,"y"),(⟨170,171⟩,"x"),(⟨160,161⟩,"x"),(⟨157,158⟩,"y"),(⟨155,156⟩,"x")] := by
  have useY := Leaf.bind (lo := 176) (pos := 179)
    (.pair ⟨177,179⟩ (.inl rfl) rfl (.use (readAt "y" 177)) (.lit 9223372036854775804 ⟨178,179⟩))
    (by intro r h; cases h) ⟨2,⟨177,179⟩,rfl,by unfold Syntax.Inside; decide⟩
  obtain ⟨_,tree⟩ := Levels.shift_tree 154 1
  refine ⟨_,.cons (.literal 143 12) ?_ (.cons (.after ⟨162,216⟩
    (.cons (.read 163) ?_ ?_ (.fork ⟨173,205⟩ (.fork ⟨174,204⟩ (.fork ⟨175,203⟩
      (.cons useY ?_ ?_ (.cons (.read 190) ?_ ?_ (.nil _ _))) ?_ ?_ (.nil _ _))
      ?_ ?_ (.nil _ _)) ?_ ?_ (.cons (.read 205) ?_ ?_ (.nil _ _))))
    (.bind (p := ⟨154,155⟩) (pat := ⟨154,155⟩) (stmt := ⟨154,157⟩) (Witness.ident "y" 154)
      (by decide) tree (by intro r h; cases h) ⟨2,⟨155,157⟩,rfl,by unfold Syntax.Inside; decide⟩
      (.check (stmt := ⟨157,159⟩) (.compare ⟨157,159⟩ (.inl rfl) (.use (readAt "y" 157)) (.lit 5 ⟨158,159⟩))
        ⟨2,⟨157,159⟩,rfl,by unfold Syntax.Inside; decide⟩ (.shift 2 (.finish ?_)))) ?_)
    ?_ (.cons (.read 218) ?_ (.nil _))),rfl⟩
  all_goals try unfold Syntax.Inside
  all_goals decide

theorem outer_capture_control :
    ∃ w, Arms 143 outerCapture w ∧ ∃ src t, Valid (model outerCapture) "demo" src ∧
      Corresponds (model outerCapture) src (w.types ++ sumWrites) t ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 12,.int 5,.int 5,.int 5,.int 3],true) ∧
      t.model.M.evA (targetEnv 9223372036854775804) t.model.M.next =
        ([.int 12,.int 9223372036854775806],false) := by
  obtain ⟨w,a,_⟩ := outer_capture_arms
  have good : observed (model outerCapture) 1 ([12,5,5,5,3].map (row "n"),true) := by
    rw [observed_iff]; decide +kernel
  obtain ⟨src,v,hit⟩ := good
  obtain ⟨t,c⟩ := (accepted a v).2.2.2
  refine ⟨w,a,src,t,v,c,c.outcome hit,atInput v c 9223372036854775804
    [12,9223372036854775806] false ?_⟩
  rw [observed_iff]; decide +kernel

end ChoiceList
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
