import Pipeline.Surface.Tr.Whole.Records.BodyExprRuns

/-! F0019, #440. Tuples check a list of occurrences in sequence. The
layout of a later element is computed with less unfolding fuel. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open Front (lay layAll layCtors)

variable {st s z : St} {d n : Nat} {v : V} {w : Option Check.Ty}
  {sp : Span} {xs : List SExpr}

private def Refines {α} (a b : Option α) := ∀ {x}, a = some x → b = some x

private theorem unchanged {α} (a : Option α) : Refines a a := fun h => h

private theorem through {α β} {a b : Option α} {f g : α → Option β}
    (arg : Refines a b) (rest : ∀ x, Refines (f x) (g x)) :
    Refines (a >>= f) (b >>= g) := by
  intro y ok
  cases h : a with
  | none => rw [h] at ok; contradiction
  | some x =>
    rw [h] at ok
    rw [arg h]
    exact rest x ok

private theorem more (st : St) (n : Nat) :
    (∀ t, Refines (lay st n t) (lay st (n+1) t)) ∧
    (∀ ts, Refines (layAll st n ts) (layAll st (n+1) ts)) ∧
    (∀ cs, Refines (layCtors st n cs) (layCtors st (n+1) cs)) := by
  induction n with
  | zero => refine ⟨?_,?_,?_⟩ <;> intro _ _ h <;> contradiction
  | succ n ih =>
    obtain ⟨single,many,ctors⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro t
      cases t <;> try exact unchanged _
      case def_ id =>
        rw [lay,lay]
        split
        · exact unchanged _
        apply through (unchanged _)
        intro decl
        split <;> first | exact unchanged _ | exact through (many _) (fun _ => unchanged _)
                        | exact through (ctors _) (fun _ => unchanged _)
      all_goals
        rw [lay,lay]
        repeat' first | exact unchanged _
                      | apply through (single _); intro x
                      | apply through (many _); intro x
    · intro ts
      cases ts with
      | nil => exact unchanged _
      | cons =>
        rw [layAll,layAll]
        exact through (single _) fun _ => through (many _) fun _ => unchanged _
    · intro cs
      cases cs with
      | nil => exact unchanged _
      | cons =>
        rw [layCtors,layCtors]
        exact through (many _) fun _ => through (ctors _) fun _ => unchanged _

theorem layoutMore {i : Nat} {t : Check.Ty} {τ : Ty} (le : i ≤ n)
    (h : lay st i t = some τ) : lay st n t = some τ := by
  induction le with
  | refl => exact h
  | step _ ih => exact (more st _).1 t ih

def tupleWants (xs : List SExpr) (w : Option Check.Ty) : List (Option Check.Ty) :=
  match w with
  | some (.tuple ts) => if ts.length == xs.length then ts.map some else xs.map fun _ => none
  | _ => xs.map fun _ => none

inductive Items (d : Nat) : St → List SExpr → List (Option Check.Ty) → St → List V → Prop where
  | nil {s : St} : Items d s [] [] s []
  | cons {s e w v a xs ws z vs} (run : (Check.exprAt d e w).run s = .ok (v,a))
      (rest : Items d a xs ws z vs) : Items d s (e :: xs) (w :: ws) z (v :: vs)

/-- A position fixes the expectation, input state, and remaining tr fuel
at that element. The prefix spends one list step per preceding value. -/
inductive Element (d : Nat) :
    St → List SExpr → List (Option Check.Ty) → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | here {s e w xs ws n} : Element d s (e::xs) (w::ws) (n+1) s e w n
  | later {s e w v a xs ws n u x t m} (run : (Check.exprAt d e w).run s = .ok (v,a))
      (rest : Element d a xs ws n u x t m) :
      Element d s (e::xs) (w::ws) (n+1) u x t m

private theorem zipRun {ws : List (Option Check.Ty)} {vs}
    (length : ws.length = xs.length)
    (h : ((xs.zip ws).mapM fun (x,w) => Check.exprAt d x w).run s = .ok (vs,z)) :
    Items d s xs ws z vs := by
  induction xs generalizing s vs ws with
  | nil =>
    cases ws with
    | nil => simp only [List.zip_nil_right,List.mapM_nil] at h; cases h; exact .nil
    | cons => contradiction
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [List.zip_cons_cons,List.mapM_cons] at h
      obtain ⟨_,_,first,rest⟩ := bindRun h
      obtain ⟨_,_,tail,done⟩ := bindRun rest
      cases done
      exact .cons first (ih (Nat.succ.inj length) tail)

theorem tupleRun
    (h : (Check.exprBodyAt (d+1) (.mk (.tuple xs) sp) w).run s = .ok (v,z)) :
    ∃ vs, Items d s xs (tupleWants xs w) z vs ∧ v.ty = .tuple (vs.map (·.ty)) := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k] at h
  obtain ⟨vs,_,run,done⟩ := bindRun h
  cases done
  refine ⟨vs,zipRun ?_ run,rfl⟩
  unfold tupleWants
  split
  · split <;> simp_all only [List.length_map,beq_iff_eq]
  · exact List.length_map _

theorem tupleLayout {vs : List V} {τ}
    (h : lay st Front.layDepth (.tuple (vs.map (·.ty))) = some τ) :
    ∃ ts, layAll st (Front.layDepth-1) (vs.map (·.ty)) = some ts ∧ τ = Front.tupTy ts := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,lay] at h
  cases eq : layAll st (Front.layDepth-1) (vs.map (·.ty)) with
  | none => rw [eq] at h; contradiction
  | some ts => rw [eq] at h; cases h; exact ⟨_,rfl,rfl⟩

theorem layoutCons {t : Check.Ty} {vs : List V} {ts}
    (h : layAll st (n+1) (t :: vs.map (·.ty)) = some ts) :
    ∃ σ rest, lay st n t = some σ ∧ layAll st n (vs.map (·.ty)) = some rest ∧
      ts = σ :: rest := by
  rw [layAll] at h
  cases eq : lay st n t with
  | none => rw [eq] at h; contradiction
  | some σ =>
    rw [eq] at h
    cases rem : layAll st n (vs.map (·.ty)) with
    | none => rw [rem] at h; contradiction
    | some rest => rw [rem] at h; cases h; exact ⟨_,_,rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
