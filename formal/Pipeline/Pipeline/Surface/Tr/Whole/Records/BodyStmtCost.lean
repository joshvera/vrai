import Pipeline.Surface.Tr.Whole.Records.BodyStmt

/-! F0019, #440. Recover the fuel spent at every reached statement.
The checker keeps the same depth for a whole list. The translator
spends one or two units each time it enters a suffix. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots stmtCost)

variable {st : St} {rs : RequestRoots st} {step : Bool} {b m : St}
  {p : Pattern} {e tail : SExpr} {ann : Option TypeExpr} {sp : Span}
  {n j d : Nat} {xs : List SStmt} {Γ Δ : TyEnv} {c c' : Cx}

/-- This uses the graph contract directly. Even segments containing
punctuation cannot make the separator disappear. -/
theorem oneOfPath {path : _root_.Surface.Path} (name : Check.pathText path = "one_of") :
    ∃ x s, path = ⟨[x],s⟩ ∧ x.text = "one_of" := by
  obtain ⟨xs,s⟩ := path
  match xs with
  | [] => exact False.elim ((by decide : "" ≠ "one_of") name)
  | [x] => exact ⟨x,s,rfl,by simpa [Check.pathText] using name⟩
  | x :: y :: ys =>
    simp only [Check.pathText,List.map_cons,String.intercalate_cons_cons] at name
    have sep : ':' ∈ "one_of".toList := by
      rw [← name,String.toList_append,String.toList_append]
      exact List.mem_append_left _ (List.mem_append_right _ (by decide))
    exact False.elim ((by decide : ':' ∉ "one_of".toList) sep)

private theorem simpleName (h : (BodyLimits.simple p).isNone = false) : Simple p := by
  unfold BodyLimits.simple at h
  split at h
  · exact ⟨_,_,_,rfl⟩
  · contradiction

theorem patternCost (complex : ¬ Simple p) :
    stmtCost false (.let_ p ann e sp) = 2 := by
  rw [stmtCost]
  cases h : (BodyLimits.simple p).isNone with
  | true => rfl
  | false => exact False.elim (complex (simpleName h))

theorem actionLetCost (plain : ¬ Draw p e) :
    stmtCost true (.let_ p ann e sp) = 2 := by
  obtain ⟨k,pos⟩ := e
  rw [stmtCost]
  simp only [↓reduceIte]
  split
  · rename_i path fn a arg he
    split
    · rename_i one
      obtain ⟨x,s,rfl,hx⟩ := oneOfPath (eq_of_beq one)
      split
      · rfl
      · rename_i notEmpty
        cases he
        exact False.elim (plain ⟨simpleName (Bool.eq_false_iff.mpr notEmpty),
          x,s,fn,a,arg,pos,rfl,hx⟩)
    · rfl
  · rfl

theorem Move.cost {stmt k} (move : Move Γ c j m step stmt k Δ c') :
    stmtCost step stmt = k := by
  cases move with
  | guard | matching => rfl
  | name ordinary _ _ =>
    cases step with
    | false => rfl
    | true => exact actionLetCost (ordinary rfl)
  | pattern complex _ _ _ _ _ =>
    cases step with
    | false => exact patternCost complex
    | true => exact actionLetCost (fun h => complex h.1)
  | bound plain _ _ _ _ _ _ => exact actionLetCost plain
  | choice draw _ _ =>
    obtain ⟨_,one,path,fn,a,arg,pos,rfl,name⟩ := draw
    simp [stmtCost,_root_.Surface.Expr.k,Check.pathText,name,BodyLimits.simple]

theorem StmtPath.room (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail step d b xs n Γ c) :
    (xs.map (stmtCost step)).sum < n := by
  induction path with
  | @root r b c xs sp Γ entry body =>
    apply BodyLimits.scanCost (r := r) selected scan _ body
    have req := entry.requested
    cases step with
    | true => exact req.imp And.left And.left
    | false =>
      obtain ⟨⟨_,q,hit,same⟩,_⟩ := req
      exact ⟨q,List.mem_of_getElem? hit,same⟩
  | suffix _ _ move ih =>
    rw [List.map_cons,List.sum_cons,move.cost] at ih
    omega

/-- Includes the empty suffix. Its final expression still needs fuel. -/
theorem StmtReached.letRoom (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step d b (.let_ p ann e sp :: xs) tail n Γ c)
    (two : if step then ¬ Draw p e else ¬ Simple p) :
    ∃ j, n = j+2 ∧ xs.length < j := by
  have room := here.path.room selected here.scan
  have cost : stmtCost step (.let_ p ann e sp) = 2 := by
    cases step
    · exact patternCost two
    · exact actionLetCost two
  rw [List.map_cons,List.sum_cons,cost] at room
  have len := BodyLimits.length_le_cost step xs
  exact ⟨n-2,by omega,by omega⟩

/-- The scanner does not install target variables. It uses the very
same recording key, unit, stack and constant context at every suffix. -/
def scanCx (c : Cx) := { caller c with self := none }

private theorem scanBindState (c : Cx) (f : SFn) :
    scanCx (c.bindState f) = scanCx c := by
  unfold Cx.bindState
  split <;> rfl

theorem StmtPath.scanned (selected : BodyLimits.roots st = .ok rs)
    (scan : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail step d b xs n Γ c) :
    BodyLimits.BlockScan (scanCx c) step n xs tail := by
  induction path with
  | @root r b c xs sp Γ entry body =>
    have req := entry.requested
    cases step with
    | true =>
      rcases req with ⟨init,_,rfl⟩ | ⟨next,_,rfl⟩
      · exact BodyLimits.scanBlock (step := true) selected scan (.inl init) body
      · rw [scanBindState]
        exact BodyLimits.scanBlock (step := true) selected scan (.inr next) body
    | false =>
      obtain ⟨⟨_,q,hit,same⟩,rfl⟩ := req
      rw [scanBindState]
      exact BodyLimits.scanBlock (step := false) selected scan ⟨q,List.mem_of_getElem? hit,same⟩ body
  | suffix _ _ move ih =>
    rw [← move.cost] at ih
    unfold scanCx
    rw [moveCaller move]
    exact ih.suffix

theorem StmtReached.scannedTail (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step d b [] tail n Γ c) :
    BodyLimits.Scanned 1000 (scanCx c) n (if step then .action tail else .value tail) :=
  (here.path.scanned selected here.scan).tail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
