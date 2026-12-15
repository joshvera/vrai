import Pipeline.Surface.Tr.FragmentCompareGuards

/-! # Experimental F0019 / #248, ordered heterogeneous action writes -/

namespace Pipeline.Surface.Tr.Fragment.CompareGuards
open _root_.Surface _root_.Surface.Check Syntax Mixed
open IntLet (inScope)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {ps : TypeWrites}
  {st : St} {id : Nat}

theorem Plan.range (plan : Plan s h sp ss ps) (loc : Suffix p ss (.mk .selfValue sp)) :
    Range p ps := by
  induction plan generalizing p with
  | done => exact ⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩
  | @guard c _ xs _ _ _ ys tree _ _ _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    have tail := ih later
    have head := (group_positions tree here).1
    refine ⟨List.forall_mem_append.mpr ⟨fun w m => sub.trans (tail.inside w m),
      group_inside tree here⟩,List.pairwise_append.mpr ⟨tail.unique,head.unique,?_⟩⟩
    intro w a v b eq
    have u := (tail.inside w a).1
    have l := (head.inside v b).2
    rw [eq] at u
    exact (Nat.not_le_of_gt l.1) (Nat.le_trans l.2 (Nat.le_trans sep u))

theorem ordered (st : St) (key : String) (id : Nat) (ps : TypeWrites) :
    (save id key st ps).typed.toList = st.typed.toList ++
      (if st.synthetic then [] else ps.reverse.map fun w =>
        (st.units[st.cur]!.path,w.1,w.2.ty id)) := by
  induction ps with
  | nil => simp [save]
  | cons w ps ih =>
    have unit : (save id key st ps).units = st.units := by
      clear ih
      induction ps with
      | nil => rfl
      | cons v ps ih =>
        change (saveType (save id key st ps) key v.1 _).units = _
        unfold saveType
        split <;> exact ih
    obtain ⟨cur,syn,_⟩ := frame id key st ps
    change (saveType (save id key st ps) key w.1 _).typed.toList = _
    cases mode : st.synthetic <;> simp [saveType,syn,cur,unit,mode,ih]

theorem push (id key st) (ps : TypeWrites) :
    save id key (inScope [] st) ps = inScope [] (save id key st ps) := by
  induction ps with
  | nil => rfl
  | cons w ps ih =>
    change saveType (save id key (inScope [] st) ps) key w.1 _ =
      inScope [] (saveType (save id key st ps) key w.1 _)
    rw [ih]
    generalize save id key st ps = t
    cases syn : t.synthetic <;> simp [inScope,saveType,syn]

/-- Reuse both contextual inference orders in the actual action scope.
Only the expression induction sees the predicate signature parameter. -/
theorem consume {c outer e ty flat n} (tree : GroupedFormula c ps flat [] n)
    (small : n ≤ 16) (input : Input s (view h) c) (loc : Located p c)
    (slots : Ready s h id st ps) (has : h.2.selfParam.isSome = true) {q} :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (save id (headerKey h) st ps) := by
  have shifted : Mixed.Scoped s (view h) id (inScope [] st) ps [] := by
    refine ⟨⟨⟨slots.scalar.layout,slots.scalar.concrete⟩,?_,slots.distinct,?_⟩,by simp⟩
    · intro _
      rw [key]
      cases slots.self has with | self ok t => exact .self ok t
    · intro w mem
      rw [key]
      obtain ⟨a,b,c,d,e⟩ := slots.fresh w mem
      exact ⟨a,b,c,d,e⟩
  have visit := ((group_runs tree small loc input).1 (d := 99995) shifted (by omega) (.inr rfl)).1
  rw [key,show write id (headerKey h) (inScope [] st) ps [] =
    save id (headerKey h) (inScope [] st) ps from rfl,push] at visit
  have stmt : (stepStmtAt (99998+1) (.require c q)).run (inScope [] st) =
      .ok ((),inScope [] (save id (headerKey h) st ps)) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,visit]
    rfl
  unfold inScope at stmt
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  rw [show checkDepth = 99998 + 2 from rfl]
  simp only [stepBlockAt,arm_scope,List.forIn_cons,StateT.run_bind,stmt,ok_bind,StateT.run_pure,
    pure_bind]

theorem Plan.run {outer} (plan : Plan s h sp ss ps) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st ps) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st ps) := by
  unfold Check.stepBlock
  induction plan generalizing st p with
  | done =>
    exact step_block_state_ok 99994 outer (slots.self has) (slots.fresh _ (.head _))
  | @guard c _ xs _ _ tail ys tree small input rest ih =>
    cases c
    obtain ⟨here,_,_,_,later⟩ := SuffixAt.require loc
    obtain ⟨head,more⟩ := slots.append
    rw [consume tree small input here head has,ih later more]
    simp only [save,List.foldr_append]

end Pipeline.Surface.Tr.Fragment.CompareGuards
