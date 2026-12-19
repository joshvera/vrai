import Pipeline.Surface.Tr.Whole.Records.BodyEndpointProbeWrite

/-! F0019, #440. Split at the first type write in checker order.
A type domain can enter a range endpoint. Value domains, filters,
projections and quantified blocks use the ordinary child windows. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory BinderVisit
open _root_.Surface.Check (St V)
open BodyLimits.Occurrence (Node add)
open BodyExpr.Lexical (Keeps)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a z : St} {u d : Nat} {s t : Span} {e root key : Expr} {xs : List Node}
  {w : Option Check.Ty} {v : V} {bs : List Binder} {g : Option Expr} {seq : Bool}

section
variable {r : St}
local notation "Tracks" => Keeps (fun s => entries s = entries r)

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Tracks (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> early_type_effect

theorem Safe.finite a : Tracks (Check.finite a) := by unfold Check.finite; early_type_effect

end

/-- Finiteness inspects the type after resolution, without recording
any endpoint. Only the type visit can account for this write. -/
theorem Written.typeDomain {te ty} (hit : Written u t b z)
    (run : (Check.domainWantAt d (.type te) w).run b = .ok (ty,z)) :
    ∃ n a, d = n+1 ∧ (Check.tyAt n te).run b = .ok (ty,a) ∧ Written u t b a := by
  cases d with
  | zero => rw [Check.domainWantAt] at run; contradiction
  | succ d =>
    rw [Check.domainWantAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,a,resolve,rest⟩ := bindRun run
    split at rest
    · contradiction
    obtain ⟨_,_,finite,done⟩ := bindRun rest
    split at done
    case isFalse =>
      obtain ⟨_,_,_,bad⟩ := bindRun done
      obtain ⟨_,_,bad,_⟩ := bindRun bad
      contradiction
    cases done
    have same : z.tyAt = a.tyAt := Safe.finite (r := a) _ rfl finite
    exact ⟨d,a,rfl,resolve,hit.1,fun empty => hit.2 (same.symm ▸ empty)⟩

theorem Written.binderVisits (hit : Written u t b z) (visits : Visits b xs z) :
    ∃ ls n rs a m, xs = ls ++ n :: rs ∧ Visits b ls a ∧ Step a n m ∧
      Written u t a m ∧ Visits m rs z := by
  induction visits with
  | nil => exact (hit.changed rfl).elim
  | @skip b a z xs frame rest ih =>
    rcases hit.cut a with early | late
    · exact (early.changed frame.unchanged).elim
    obtain ⟨_,_,_,_,_,rfl,pre,step,write,post⟩ := ih late
    exact ⟨_,_,_,_,_,rfl,.skip frame pre,step,write,post⟩
  | @cons b a z n xs step rest ih =>
    rcases hit.cut a with early | late
    · exact ⟨[],n,xs,b,a,rfl,.nil,step,early,rest⟩
    obtain ⟨ls,_,_,_,_,rfl,pre,check,write,post⟩ := ih late
    exact ⟨n::ls,_,_,_,_,rfl,.cons step pre,check,write,post⟩

/-- For a type domain retain the binder occurrence and the prefix
that brought the checker to its type, including earlier allocations. -/
def BinderInput (u : Nat) (t : Span) (b z : St) (root : Expr) : Prop :=
  InputWrite u t b z root ∨
    ∃ ls p te loc rs source a m d ty, Visits b ls a ∧ Valid a ∧
      (Check.tyAt d te).run a = .ok (ty,m) ∧ Written u t a m ∧
      List.Perm source (ls ++ Node.binder (.mk p (.type te) loc) :: rs) ∧
      ∀ i, walk (i+1) (.expr root) = (do add .expression root.sp; source.forM (walk i))

theorem Written.binderSchedule (hit : Written u t b z) (order : Schedule b z root xs) :
    BinderInput u t b z root := by
  obtain ⟨visits,source,extra,perm,walked⟩ := order
  obtain ⟨ls,n,rs,a,m,rfl,pre,step,write,post⟩ := hit.binderVisits visits
  cases step with
  | @part _ _ _ x _ run valid good =>
    cases x with
    | expr => exact .inl (write.input (pre.segment.window post.segment valid .expr perm walked) good run)
    | block => exact .inl (write.scoped (pre.segment.window post.segment valid .block perm walked) good run)
  | value run valid good =>
    exact .inl (write.input (pre.segment.window post.segment valid .domain perm walked) good run)
  | type run valid _ =>
    obtain ⟨_,_,_,resolve,used⟩ := write.typeDomain run
    rw [List.append_assoc,List.cons_append] at perm
    exact .inr ⟨ls,_,_,_,rs ++ extra,source,_,_,_,_,pre,valid,resolve,used,perm,walked⟩

theorem Written.collectionInputs (hit : Written u t b z) (valid : Valid b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.exprBodyAt (d+1) (.mk (collect seq e bs g) s) w).run b = .ok (v,z)) :
    BinderInput u t b z (.mk (collect seq e bs g) s) :=
  hit.binderSchedule (collectionSchedule valid dest run)

theorem Written.quantifiedInputs {q body} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.exprBodyAt (d+1) (.mk (.quant q bs body) s) w).run b = .ok (v,z)) :
    BinderInput u t b z (.mk (.quant q bs body) s) :=
  hit.binderSchedule (quantifiedSchedule valid run)

theorem Written.mapInputs (hit : Written u t b z) (valid : Valid b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.exprBodyAt (d+1) (.mk (.mapOf key e bs) s) w).run b = .ok (v,z)) :
    BinderInput u t b z (.mk (.mapOf key e bs) s) := by
  rcases mapSchedule valid dest run with ⟨order,_⟩ | order <;> exact hit.binderSchedule order

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
