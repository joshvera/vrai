import Pipeline.Surface.Tr.Whole.Records.BodyEndpointChainWrite

/-! F0019, #440. Locate the first ordinary type write in a scoped
value block. An annotation can itself check an endpoint before the
initializer runs. Pattern installation cannot write expression types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory Conditions
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)
open BodyExpr.Lexical (Keeps)

variable {b a m z : St} {u d : Nat} {s t : Span} {e x : Expr}
  {w : Option Check.Ty} {v : V} {q : _root_.Surface.Block}

open BodyStmt (values valuesCons)

section
variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; early_type_effect

theorem Safe.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> early_type_effect

theorem Safe.showQ a : Tracks (Check.showQ a) := by unfold Check.showQ; early_type_effect

theorem Safe.bind {name ty plain} : Tracks (Check.bind name ty plain) := by
  unfold Check.bind; early_type_effect

theorem Safe.structFields a : Tracks (Check.structFields a) := by
  unfold Check.structFields; early_type_effect

theorem Safe.structPattern a b c d e f : Tracks (Check.structPattern a b c d e f) := by
  unfold Check.structPattern; early_type_effect

theorem Safe.letPattern (n : Nat) p ty plain : Tracks (Check.letPatternAt n p ty plain) := by
  induction n generalizing p ty plain <;> rw [Check.letPatternAt.eq_def] <;>
    dsimp only <;> early_type_effect

end

/-- Keep the actual block suffix for an annotation. In particular the
type visit starts before the initializer, in the scope of earlier lets. -/
inductive InputWrite (u : Nat) (t : Span) (b z : St) (e : Expr) : Prop where
  | child {x : Expr} (write : ChildWrite u t b z e x)
  | annotation {a m h : St} {d : Nat} {p : Pattern} {te : TypeExpr} {rhs : Expr}
      {pos : Span} {ss : List Stmt} {tail : Expr} {loc : Span} {ty : Check.Ty}
      (part : Window b z (.expr e) a m
        (.block (.mk (.let_ p (some te) rhs pos :: ss) tail loc)))
      (run : (Check.tyAt d te).run a = .ok (ty,h)) (write : Written u t a h)

theorem Written.input (hit : Written u t a m)
    (part : Window b z (.expr e) a m (.expr x))
    (good : Index.Good (extent a) w) (run : (Check.exprAt d x w).run a = .ok (v,m)) :
    InputWrite u t b z e := by
  obtain ⟨_,visit⟩ := ValueRun.full run
  exact .child ⟨_,_,_,_,part.slice,good,visit,hit⟩

theorem Written.sequence {ss tail}
    (hit : Written u t a m) (part : Window b z (.expr e) a m (.block (.mk ss tail s)))
    (good : Index.Good (extent a) w) (run : (values d w ss tail).run a = .ok (v,m)) :
    InputWrite u t b z e := by
  induction ss generalizing a with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    exact hit.input (part.trans (finalWindow part.valid)) good run
  | cons stmt ss ih =>
    obtain ⟨mid,head,rest⟩ := valuesCons run
    rcases hit.cut mid with early | later
    · cases stmt with
      | require | requireLet => contradiction
      | let_ p ann rhs pos =>
        obtain ⟨_,_,⟨before,r,after,read,expr,_,pat⟩⟩ := BodyStmt.rhsRun head
        rcases early.cut before with annot | value
        · cases ann with
          | none => cases read; exact (annot.changed rfl).elim
          | some te =>
            rw [Option.mapM_some,← bind_pure_comp] at read
            obtain ⟨_,_,check,done⟩ := bindRun read
            cases done
            exact .annotation part check annot
        rcases value.cut after with input | bind
        · obtain ⟨child,dest⟩ := inputWindow (r := r) (s := s) (pos := pos)
            part.valid read pat rest
          exact input.input (part.trans child) dest expr
        exact (bind.changed (Safe.letPattern (r := after) _ _ _ _ rfl pat)).elim
    obtain ⟨next,dest⟩ := nextWindow (z := m) (ss := ss) (t := tail) (s := s) part.valid head good
    exact ih later (part.trans next) dest rest

theorem Written.scoped (hit : Written u t a m) (part : Window b z (.expr e) a m (.block q))
    (good : Index.Good (extent a) w) (run : (Check.blockAt d q w).run a = .ok (v,m)) :
    InputWrite u t b z e := by
  obtain ⟨ss,tail,loc⟩ := q
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨first,last,enter,body,leave⟩ := scopeRun run
    obtain ⟨_,_,seq,done⟩ := bindRun body
    cases done
    obtain ⟨scope,dest⟩ := pastScope part.valid enter leave good (.mk ss tail loc)
    have inside : Written u t first last := by cases enter; cases leave; exact hit
    exact inside.sequence (part.trans scope) dest seq

theorem Written.block (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.block q) s) w).run b = .ok (v,z)) :
    InputWrite u t b z (.mk (.block q) s) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  exact hit.scoped (blockWindow valid) good body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
