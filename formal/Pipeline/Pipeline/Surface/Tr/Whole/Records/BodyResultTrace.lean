import Pipeline.Surface.Tr.Whole.Records.BodyBindings

/-! F0019, #440. Result functions with a propagating let use the checker
loop in fnBlock. It checks the operand of each propagating let and
starts each child at checkDepth. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface
open _root_.Surface.Check (M St V)
open BodyHistory (bindRun scopeRun)
open BodyBindings (Write writes push origins)

variable {s z : St} {v : V} {ss : List SStmt} {tail : SExpr} {failure ret : Check.Ty}

inductive ResultSuffixes (failure ret : Check.Ty) (tail : SExpr) (v : V) (z : St) :
    St → List SStmt → Prop where
  | done {s : St} (run : (Check.exprAt checkDepth tail (some ret)).run s = .ok (v,z)) :
      ResultSuffixes failure ret tail v z s []
  | propagate {s : St} {x : Ident} {path pat inner sp loc val a ok b rest}
      (operand : (Check.exprAt checkDepth inner none).run s = .ok (val,a))
      (sameError : (Check.resultParts val.ty).run a = .ok (some (ok,failure),a))
      (bound : (Check.bind x.text ok).run a = .ok ((),b))
      (suffix : ResultSuffixes failure ret tail v z b rest) :
      ResultSuffixes failure ret tail v z s
        (.let_ (.mk (.path ⟨[x],path⟩) pat) none (.mk (.try_ inner) sp) loc :: rest)
  | ordinary {s : St} {p ann e sp w u val a b rest}
      (annotation : (ann.mapM (Check.tyAt checkDepth)).run s = .ok (w,u))
      (rhs : (Check.exprAt checkDepth e w).run u = .ok (val,a))
      (pattern : (Check.letPatternAt checkDepth p val.ty val.plain).run a = .ok ((),b))
      (post : b = (writes checkDepth p val.ty val.plain).foldl push a)
      (order : (writes checkDepth p val.ty val.plain).map Write.origin = origins p)
      (suffix : ResultSuffixes failure ret tail v z b rest) :
      ResultSuffixes failure ret tail v z s (.let_ p ann e sp :: rest)

def ResultTrace (p : BodyHistory.Block) : Prop :=
  p.sig.action = false ∧ ∃ id, p.sig.result = .def_ id ∧
  ∃ xs e sp ok failure b a v t,
    p.item.body = .mk xs e sp ∧ Check.hasTryLet xs = true ∧
    (Check.resultParts p.sig.result).run p.start = .ok (some (ok,failure),p.start) ∧
    Check.enter.run p.start = .ok ((),b) ∧
    ResultSuffixes failure p.sig.result e v a b xs ∧
    Check.leave.run a = .ok ((),t)

private theorem partsState {t pair} (run : (Check.resultParts t).run s = .ok (pair,z)) :
    z = s := by
  unfold Check.resultParts at run
  split at run
  · rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run <;> cases run <;> rfl
  · cases run; rfl

private def resultLoop (failure ret : Check.Ty) (ss : List SStmt) (tail : SExpr) : M V := do
  for stmt in ss do Check.resultStmt failure stmt
  Check.expr tail (some ret)

private theorem resultSuffixes (plain : s.structLets = false)
    (run : (resultLoop failure ret ss tail).run s = .ok (v,z)) :
    ResultSuffixes failure ret tail v z s ss := by
  induction ss generalizing s with
  | nil =>
    simp only [resultLoop,List.forIn_nil,pure_bind] at run
    exact .done run
  | cons stmt ss ih =>
    unfold resultLoop at run
    rw [List.forIn_cons,bind_assoc,bind_assoc] at run
    obtain ⟨⟨⟩,b,head,next⟩ := bindRun run
    simp only [pure_bind] at next
    have safe := BodyHistory.Pass.step checkDepth
    unfold Check.resultStmt at head
    split at head
    · obtain ⟨val,a,operand,restParts⟩ := bindRun head
      obtain ⟨pair,c,parts,rest⟩ := bindRun restParts
      obtain rfl := partsState parts
      split at rest
      · rename_i ok got
        split at rest
        · obtain ⟨_,_,_,h⟩ := bindRun rest
          obtain ⟨_,_,_,h⟩ := bindRun h
          obtain ⟨_,_,bad,_⟩ := bindRun h
          contradiction
        · rename_i same
          simp at same
          subst got
          have flag := ((safe.exprAt _ _).run (b := true) operand).structLets.trans plain
          exact .propagate operand parts rest (ih
            (((BodyHistory.Pass.Safe.bind _ _ _).run (b := true) rest).structLets.trans flag) next)
      · obtain ⟨_,_,_,h⟩ := bindRun rest
        obtain ⟨_,_,_,h⟩ := bindRun h
        contradiction
    · obtain ⟨_,_,ann,rest⟩ := bindRun head
      obtain ⟨_,_,rhs,pat⟩ := bindRun rest
      have flag := (BodyBindings.annotationPass (d := checkDepth) ann).structLets.trans plain
      have before := ((safe.exprAt _ _).run (b := true) rhs).structLets.trans flag
      have after := ((safe.letPatternAt _ _ _).run (b := true) pat).structLets.trans before
      obtain ⟨post,order⟩ := BodyBindings.patternTrace before pat
      exact .ordinary ann rhs pat post order (ih after next)
    all_goals contradiction

theorem traceResult {p : BodyHistory.Block} {id sp}
    (plain : p.start.structLets = false) (value : p.sig.action = false)
    (nominal : p.sig.result = .def_ id) (body : p.item.body = .mk ss tail sp)
    (has : Check.hasTryLet ss = true)
    (run : (Check.resultBlock (.mk ss tail sp) p.sig.result).run p.start = .ok (v,z)) :
    ResultTrace p := by
  unfold Check.resultBlock at run
  simp only [has,↓reduceIte] at run
  obtain ⟨pair,u,parts,run⟩ := bindRun run
  have same := partsState parts
  subst u
  split at run
  · rename_i ok failure
    obtain ⟨b,a,entered,loop,left⟩ := scopeRun run
    refine ⟨value,id,nominal,ss,tail,sp,ok,failure,b,a,v,z,body,has,parts,entered,?_,left⟩
    exact resultSuffixes (by cases entered; exact plain) loop
  · contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
