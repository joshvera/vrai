import Pipeline.Surface.Tr.Whole.Records.BodyNameMember

/-! F0019, #440. Preserve a callee's vacant name through the enclosing
value sequence, including an inferred tail and all scope changes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

open Conditions
open BodyStmt (binding values valuesCons)
variable {ss : List Stmt} {tail root : Expr} {q : _root_.Surface.Block}

private theorem grows {n} : ByRole.Grows sp (suffixSites n ss tail) .resolution :=
  ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit

private theorem afterValues {k : FocusAt true} {n}
    (run : (values d w ss tail).run b = .ok (v,z))
    (apart : ByRole.Apart k.key.span (suffixSites n ss tail) .resolution)
    (start : State k b) : State k z := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    rw [suffixNil] at apart
    exact ((Slots.step d).exprAt _ _ (child.expr fun _ => apart) start run).1
  | cons stmt _ ih =>
    obtain ⟨_,head,rest⟩ := valuesCons run
    rw [suffixCons] at apart
    obtain ⟨first,last⟩ := apart.seq ByRole.growsStmt grows
    exact ih rest last (prefixStep (act := false) (stmt := stmt) (d := d)
      (child.stmt fun _ => first) start head)

theorem Vacant.sequence (site : Vacant x sp a u) (trace : InputAt tail b z ss a u x) :
    VacantSuffix ss tail sp b z := by
  induction trace with
  | tail => exact site.last
  | next head _ ih =>
    exact (ih site).prefix (act := false) (before := [_]) (.next head .here)
  | @head before after b z a ann d w dest p ss rhs pos v result read pat rest =>
    have head : VacantHead (.let_ p ann rhs pos) sp b a :=
      site.input read (fun h => ((Slots.step d).letPatternAt _ _ _ h pat).1)
    constructor
    · intro n; rw [suffixCons]; exact ByRole.Cost.seq (head.cost n) grows
    intro k n eq room start
    rw [suffixCons] at room
    obtain ⟨input,later⟩ := room.split (head.cost n) grows
    rw [← eq] at later
    exact afterValues rest (later.none grows) (head.keep eq input start)

/-- A part can be either a guard expression or an entire branch block.
Its occurrence walk has no dependence on the checker's choice of seed. -/
structure VacantPart (p : Part) (sp : Span) (b z : St) : Prop where
  cost : ∀ n, ByRole.Cost sp (walk n p.node) 1 .resolution
  keep : ∀ {k : FocusAt true} {n}, k.key.span = sp →
    ByRole.Room sp (walk n p.node) 1 .resolution → State k b → State k z

structure PartSlice (b z : St) (root : Expr) (a u : St) (p : Part) : Prop where
  window : Window b z (.expr root) a u p
  names : ∀ {pos}, VacantPart p pos a u → Vacant root pos b z

theorem PartSlice.block (valid : Index.State (Index.extent b) b) :
    PartSlice b z (.mk (.block q) s) b z (.block q) := by
  refine ⟨blockWindow valid,?_⟩
  intro pos site
  have walks (n : Nat) : walk (n+1) (.expr (.mk (.block q) s)) =
      (do BodyLimits.Occurrence.add .expression s; walk n (.block q)) := by
    rw [BodyLimits.Occurrence.visit]
  constructor
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n => rw [walks]; exact ByRole.Cost.seq ByRole.growsAdd (site.cost n)
  intro k n eq room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [walks] at room
    exact site.keep eq (room.split ByRole.growsAdd (site.cost n)).2

theorem PartSlice.input {before after : St} (part : PartSlice b z root a u (.block (.mk ss tail s)))
    (enter : Check.enter.run a = .ok ((),before)) (leave : Check.leave.run after = .ok ((),u))
    (scope : Window a u (.block (.mk ss tail s)) before after (.block (.mk ss tail s)))
    (item : OrderedInput before after ss tail s x) : NamePiece b z root x := by
  obtain ⟨_,_,_,_,_,sub,run,good,trace⟩ := item
  refine NamePiece.full ⟨(part.window.trans (scope.trans sub)).slice,?_⟩ run good
  intro pos site
  have held := site.sequence trace
  apply part.names
  constructor
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      simp only [Part.node,blockSites]
      exact held.cost n
  intro k n eq room start
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Part.node,blockSites] at room
    exact (Safe.leave (held.keep (n := n) eq room (Safe.enter start enter).1) leave).1


def BlockInputs (P : Expr → Prop) : _root_.Surface.Block → Prop
  | .mk ss t _ => P t ∧ ∀ stmt ∈ ss,
      ∃ p ann y pos, stmt = .let_ p ann y pos ∧ BindingKnown p ∧ P y

theorem PartSlice.inputs {P : Expr → Prop} (part : PartSlice b z root a u (.block q))
    (run : (Check.blockAt d q w).run a = .ok (v,u)) (dest : Index.Good (Index.extent a) w)
    (lift : ∀ {x}, NamePiece b z root x → P x) : BlockInputs P q := by
  obtain ⟨ss,tail,loc⟩ := q
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨_,_,enter,body,leave⟩ := scopeRun run
    obtain ⟨_,_,seq,last⟩ := bindRun body
    cases last
    obtain ⟨scope,good⟩ := pastScope part.window.valid enter leave dest (.mk ss tail loc)
    have all := orderedInputs (s := loc) scope.valid seq good
    refine ⟨lift (part.input enter leave scope all.1),?_⟩
    intro stmt hit
    obtain ⟨_,_,_,_,eq,known,input⟩ := all.2 stmt hit
    exact ⟨_,_,_,_,eq,known,lift (part.input enter leave scope input)⟩

/-- The visit starts at the parent body. Account for its final writes
before crossing the rest of the enclosing committed checker run. -/
theorem Framed.bodyInterval (seen : Framed c e) :
    ∃ d b v w z, (Check.exprBodyAt (d+1) e w).run b = .ok (v,z) ∧
      Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧
      b.cur = c.unit ∧ Pass.During z c.st ∧
      ∀ {x}, NamePiece b z e x → Framed c x := by
  obtain ⟨_,_,_,_,run,valid,good,home,post,keep,frame⟩ := seen.visit
  obtain ⟨_,_,_,full,body,later⟩ := checkedBody run
  refine ⟨_,_,_,_,_,body,valid,good,home,later.trans post,?_⟩
  rintro x ⟨_,_,_,_,piece,dest,hit⟩
  have part := piece.finish full body
  exact ⟨_,_,_,_,hit,part.types.valid,dest,part.types.pre.cur.trans home,
    part.types.post.trans post,fun site => keep (part.inside site),
    fun site => frame (part.names site)⟩

theorem Framed.body (seen : Framed c e) :
    ∃ d b v w z, (Check.exprBodyAt (d+1) e w).run b = .ok (v,z) ∧
      Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w ∧
      ∀ {x}, NamePiece b z e x → Framed c x := by
  obtain ⟨_,_,_,_,_,body,valid,good,_,_,lift⟩ := seen.bodyInterval
  exact ⟨_,_,_,_,_,body,valid,good,lift⟩

theorem Framed.block (seen : Framed c (.mk (.block q) s)) : BlockInputs (Framed c) q := by
  obtain ⟨_,_,_,_,_,body,valid,good,lift⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  exact (PartSlice.block (s := s) valid).inputs body good lift

theorem BlockInputs.step {P : Expr → Prop} {i n j k : Nat} {leaf next : Child}
    {err : BodyLimits.Problem} (inputs : BlockInputs P q)
    (edge : ChildEdge i (.job c n (.block false q)) k next)
    (rest : ChildPath k next j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ P y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  obtain ⟨ss,t,pos⟩ := q
  obtain ⟨tail,lets⟩ := inputs
  cases edge with
  | tail => exact ⟨_,_,_,Nat.lt_succ_self _,tail,rest⟩
  | statement plan need _ =>
    obtain ⟨_,_,_,_,rfl,_,input⟩ := lets _ (List.mem_append_right _ List.mem_cons_self)
    cases plan with
    | rejected => exact False.elim need
    | let_ _ _ how =>
      cases how
      obtain ⟨_,more⟩ := assignmentPath need rest gap
      exact ⟨_,_,_,Nat.lt_succ_self _,input,more⟩

theorem BlockInputs.follow {P : Expr → Prop} {i n j : Nat} {leaf : Child} {err : BodyLimits.Problem}
    (checked : ∀ {x}, P x → CheckedValue c x) (inputs : BlockInputs P q)
    (path : ChildPath i (.job c n (.block false q)) j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ P y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases path with
  | here =>
    obtain ⟨ss,t,pos⟩ := q
    obtain ⟨_,lets⟩ := inputs
    cases gap with
    | statement _ _ plan why _ _ =>
      obtain ⟨_,_,_,_,rfl,known,input⟩ := lets _ (List.mem_append_right _ List.mem_cons_self)
      cases plan with
      | rejected => exact nomatch why.2
      | let_ _ _ how =>
        cases how
        obtain ⟨_,absent,_⟩ := Requirements.unpackMissing known why
        obtain ⟨_,hit⟩ := (checked input).recorded
        exact nomatch absent.symm.trans hit
  | down edge rest => exact inputs.step edge rest gap

theorem BlockInputs.descend {i n j : Nat} {leaf : Child} {err : BodyLimits.Problem}
    (inputs : BlockInputs (Framed c) q)
    (path : ChildPath i (.job c n (.block false q)) j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ Framed c y ∧ ChildPath k (.job c f (.value y)) j leaf :=
  follow Framed.checked inputs path gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
