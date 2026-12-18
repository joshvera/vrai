import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan

/-! F0019, #440. Tuple translation follows the checker in source order.
The list recursion spends one unit per preceding element, even when
the enclosing let has already paid for a destination type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyStmt (Frame)
open ValueScan (scanCx)

variable {st b a z mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {s : Span} {xs : List SExpr}

private theorem nextFrame {e : SExpr} {v : V}
    (frame : Frame b Γ c) (run : (Check.exprAt d e w).run b = .ok (v,a))
    (keep : a.body = b.body ∧ a.within = b.within) : Frame a Γ c := by
  obtain ⟨body,owner⟩ := keep
  have effect := ((BodyHistory.Pass.step d).exprAt _ _).run (b := true) run
  refine ⟨effect.cur.trans frame.unit,owner.trans frame.owner,frame.active,
    effect.record.trans frame.recording,?_⟩
  constructor
  · rw [body]; exact frame.scope.receiver
  · rw [body]; exact frame.scope.visible

/-- Only earlier elements have a successor whose frame depends on them.
Keep the input and output of the actual visit, including its expectation. -/
def PreservesTuplePrefix (rs : BodyLimits.RequestRoots st) (Γ : TyEnv) (c : Cx)
    (d : Nat) (b : St) (xs : List SExpr) (w : Option Check.Ty) (fuel : Nat)
    (keep : SExpr → St → St → Prop := fun _ a y => y.body = a.body ∧ y.within = a.within) : Prop :=
  ∀ {pre e t rest vs a i p m v y σ}, componentChecks xs w = pre ++ (e,t)::rest →
    rest ≠ [] → (pre.mapM fun x => Check.exprAt d x.1 x.2).run b = .ok (vs,a) →
    d = i+2 → Visit rs i a e t p m v y (fuel-(2+pre.length)) Γ c σ →
    keep e a y

private theorem appendOne {pre : List (SExpr × Option Check.Ty)}
    {vs : List V} {e : SExpr} {t : Option Check.Ty} {v : V}
    (earlier : (pre.mapM fun x => Check.exprAt d x.1 x.2).run b = .ok (vs,a))
    (expr : (Check.exprAt d e t).run a = .ok (v,z)) :
    ((pre ++ [(e,t)]).mapM fun x => Check.exprAt d x.1 x.2).run b = .ok (vs ++ [v],z) := by
  rw [List.mapM_append,List.mapM_cons,List.mapM_nil]
  simp only [StateT.run_bind,earlier,BodyHistory.okBind,expr,StateT.run_pure,pure_bind]
  rfl

private theorem itemsLength {ws vs} (items : BodyExpr.Items d a xs ws z vs) :
    ws.length = xs.length := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

/-- Remove precisely the caller's conversion charge before indexing
the tuple. The checked prefix and the translator count the same items. -/
theorem ValueEntry.tupleBudget {mark fee}
    (entry : ValueEntry c s mark fee)
    (scan : Scanned (depth+1) (scanCx c) (n+fee) (.value (.mk (.tuple xs) s))) :
    xs.length + 1 < n ∧ ∀ {e i}, (e,i) ∈ xs.zipIdx →
      ∃ k, n = k+(2+i) ∧ Scanned depth (scanCx c) k (.value e) := by
  simpa only [entry.charge,Nat.add_sub_cancel] using tupleRemaining scan

private theorem scannedItems {mark fee} {ys ws vs ts} {j k : Nat}
    {pre : List (SExpr × Option Check.Ty)} {seen : List V}
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after (fuel+fee) Γ c τ)
    (fits : n ≤ fuel)
    (scan : Scanned (depth+1) (scanCx c) (n+fee) (.value (.mk (.tuple xs) s)))
    (entry : ValueEntry c s mark fee)
    (stable : PreservesTuplePrefix rs Γ {c with met := mark} d b xs w fuel)
    (child : ∀ {i u e t p m v y σ k f}, e ∈ xs → d = i+2 → k < n → k ≤ f →
      Visit rs i u e t p m v y f Γ {c with met := mark} σ → Scanned depth (scanCx c) k (.value e) →
      ∃ x, tr k Φ Γ {c with met := mark} e = .ok ⟨σ,x⟩)
    (items : BodyExpr.Items d a ys ws z vs)
    (frame : ys ≠ [] → Frame a Γ {c with met := mark})
    (position : componentChecks xs w = pre ++ ys.zip ws)
    (earlier : (pre.mapM fun x => Check.exprAt d x.1 x.2).run b = .ok (seen,a))
    (cost : n = k+1+pre.length) (room : ys.length < k)
    (le : j ≤ Front.layDepth) (layout : Front.layAll st j (vs.map (·.ty)) = some ts) :
    ∃ terms, trList k Φ Γ {c with met := mark} ys = .ok terms ∧ terms.map (·.ty) = ts := by
  induction items generalizing j k ts pre seen with
  | nil =>
    cases k with
    | zero => contradiction
    | succ =>
      cases j with
      | zero => contradiction
      | succ => cases layout; exact ⟨[],by rw [trList]; rfl,rfl⟩
  | @cons a e t v y ys ws z vs run rest ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      cases j with
      | zero => contradiction
      | succ j =>
        rw [List.zip_cons_cons] at position
        obtain ⟨h,size,test⟩ := (entry.tupleBudget scan).2 (tuplePosition position)
        have eq : h = k := by omega
        subst h
        obtain ⟨σ,ts,head,tail,rfl⟩ := BodyExpr.layoutCons layout
        have full := BodyExpr.layoutMore (Nat.le_of_succ_le le) head
        have path : ValuePath rs Γ {c with met := mark} d a e t (fuel-(2+pre.length)) := by
          refine .element (xs := xs) (s := s) (w := w) (fee := fee) (mark := mark) ?_ entry position earlier
          rw [show fuel - (2+pre.length) + 2 + pre.length = fuel by omega]
          exact here.path
        have opened : ∃ sc : BodyLimits.ScanCx, sc.toCx = scanCx c ∧
            BodyLimits.Failure.visit depth sc k (.value e) = .ok () := ⟨_,rfl,test⟩
        obtain ⟨sc,same,ok⟩ := opened
        obtain ⟨i,p,m,depthEq,trace⟩ := BodyExpr.traceExpr run
        have first := frame (by simp)
        have sub : Visit rs i a e t p m v y (fuel-(2+pre.length)) Γ {c with met := mark} σ := by
          obtain ⟨q,inner,meet,_⟩ := trace.continuation
          rw [depthEq] at path run
          exact ⟨here.checked,here.clear,path,first,here.finalState,
            scannedValueSite (c := {c with met := mark}) same ok,trace.body,⟨q,inner,meet⟩,run,full⟩
        have mem := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp
          (tuplePosition position))
        obtain ⟨x,term⟩ := child mem depthEq (by omega) (by omega) sub test
        have next : ys ≠ [] → Frame y Γ {c with met := mark} := by
          intro nonempty
          refine nextFrame first run (stable position ?_ earlier depthEq sub)
          have len := itemsLength rest
          simp [← List.length_eq_zero_iff,len,List.length_zip]
          exact fun h => nonempty (List.length_eq_zero_iff.mp h)
        obtain ⟨out,more,types⟩ := ih next (by simpa using position) (appendOne earlier run)
          (by simp; omega) (Nat.lt_of_succ_lt_succ room) (Nat.le_of_succ_le le) tail
        exact ⟨⟨σ,x⟩::out,tupleCons term more,by simp only [List.map_cons,types]⟩

/-- The list and layout traversals follow the same checked elements.
The recursive call receives both budgets, with no equality assumed. -/
theorem ValueEntry.tupleTerm {mark fee}
    (entry : ValueEntry c s mark fee)
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after (fuel+fee) Γ c τ)
    (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) (n+fee) (.value (.mk (.tuple xs) s)))
    (stable : PreservesTuplePrefix rs Γ {c with met := mark} d b xs w fuel)
    (child : ∀ {i u e t p m v y σ k f}, e ∈ xs → d = i+2 → k < n → k ≤ f →
      Visit rs i u e t p m v y f Γ {c with met := mark} σ → Scanned (depth-1) (scanCx c) k (.value e) →
      ∃ x, tr k Φ Γ {c with met := mark} e = .ok ⟨σ,x⟩) :
    ∃ term, tr n Φ Γ {c with met := mark} (.mk (.tuple xs) s) = .ok ⟨τ,term⟩ := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    have room := (entry.tupleBudget scan).1
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨vs,items,ty⟩ := BodyExpr.tupleRun here.body
      have layout := here.rawLayout
      rw [ty] at layout
      obtain ⟨ts,lay,rfl⟩ := BodyExpr.tupleLayout layout
      have frame : Frame b Γ {c with met := mark} :=
        ⟨here.frame.unit,here.frame.owner,here.frame.active,here.frame.recording,
          ⟨here.frame.scope.receiver,here.frame.scope.visible⟩⟩
      obtain ⟨terms,translated,types⟩ := scannedItems (pre := []) (seen := [])
        here fits scan entry stable child items (fun _ => frame) rfl rfl rfl
        (Nat.lt_of_succ_lt_succ room) (Nat.sub_le ..) lay
      subst ts
      cases entry with
      | plain absent =>
        change ∃ term, tr (n+1) Φ Γ c (.mk (.tuple xs) s) = .ok ⟨_,term⟩
        rw [tr,absent]
        simp only [translated]
        exact ⟨_,rfl⟩
      | marked hit =>
        let cx := {c with met := some (c.unit,s.lo,s.hi)}
        have skip : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by simp [cx]
        change trList n Φ Γ cx xs = .ok terms at translated
        change cx.wantAtRec cx.unit s = _ at hit
        change ∃ term, tr (n+1) Φ Γ cx (.mk (.tuple xs) s) = .ok ⟨_,term⟩
        rw [tr,hit]
        simp only [skip,Bool.false_eq_true,↓reduceIte,translated]
        exact ⟨_,rfl⟩

/-- Without a new conversion the tuple is ready in the caller context. -/
theorem scannedTuple
    (here : Visit rs (d+1) b (.mk (.tuple xs) s) w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.tuple xs) s)))
    (plain : c.wantAtRec c.unit s = none)
    (stable : PreservesTuplePrefix rs Γ c d b xs w fuel)
    (child : ∀ {i u e t p m v y σ k f}, e ∈ xs → d = i+2 → k < n → k ≤ f →
      Visit rs i u e t p m v y f Γ c σ → Scanned (depth-1) (scanCx c) k (.value e) →
      ∃ x, tr k Φ Γ c e = .ok ⟨σ,x⟩) :
    BodyExpr.Ready n Φ Γ c (.mk (.tuple xs) s) τ := by
  apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
  exact (ValueEntry.plain plain).tupleTerm (n := n) (fuel := fuel) here fits scan stable child

/-- The checked Boolean can be used as a value or through trAt at
the next higher budget, even under a tuple expectation. -/
theorem scannedBool {value : Bool}
    (here : Visit rs d b (.mk (.bool value) s) w raw mid result after fuel Γ c τ)
    (scan : Scanned depth (scanCx c) n (.value (.mk (.bool value) s)))
    (plain : c.wantAtRec c.unit s = none) :
    BodyExpr.Ready n Φ Γ c (.mk (.bool value) s) τ := by
  have body := here.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
    obtain ⟨_,ty,term⟩ := BodyExpr.checkedBool (Φ := Φ) (Γ := Γ) (k := k) body plain
    have layout := here.rawLayout
    rw [ty] at layout
    cases layout
    exact BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction) ⟨_,term⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
