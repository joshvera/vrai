import Pipeline.Surface.Tr.Whole.Records.BodyLayoutFailure

/-! F0019, #440. The diagnostic walk checks siblings at the same depth.
The layout also spends fuel crossing each list cell, including the final
empty list. Record those steps using only the source declarations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open Front (CTy lay layAll layCtors)
open BodyLimits (explainLayout eachScan splitRun)

inductive Work where
  | type (t : CTy)
  | fields (ts : List CTy)
  | rows (cs : List Check.Ctor)

inductive Exhausted (st : Check.St) : Nat → Work → Prop where
  | zero : Exhausted st 0 job
  | option (h : Exhausted st n (.type t)) : Exhausted st (n+1) (.type (.option t))
  | seq (h : Exhausted st n (.type t)) : Exhausted st (n+1) (.type (.seq t))
  | set (h : Exhausted st n (.type t)) : Exhausted st (n+1) (.type (.set t))
  | key (h : Exhausted st n (.type k)) : Exhausted st (n+1) (.type (.map k v))
  | value (h : Exhausted st n (.type v)) : Exhausted st (n+1) (.type (.map k v))
  | tuple (h : Exhausted st n (.fields ts)) : Exhausted st (n+1) (.type (.tuple ts))
  | record (visible : st.opaqueTys.contains i = false)
      (decl : st.types[i]? = some ⟨name,.struct fs⟩)
      (h : Exhausted st n (.fields (fs.map (·.ty)))) : Exhausted st (n+1) (.type (.def_ i))
  | variant (visible : st.opaqueTys.contains i = false)
      (decl : st.types[i]? = some ⟨name,.variant cs⟩)
      (h : Exhausted st n (.rows cs)) : Exhausted st (n+1) (.type (.def_ i))
  | field (h : Exhausted st n (.type t)) : Exhausted st (n+1) (.fields (t :: ts))
  | nextField (h : Exhausted st n (.fields ts)) : Exhausted st (n+1) (.fields (t :: ts))
  | payload {k : Check.Ctor} (h : Exhausted st n (.fields (k.fields.map (·.ty)))) :
      Exhausted st (n+1) (.rows (k :: cs))
  | nextRow (h : Exhausted st n (.rows cs)) : Exhausted st (n+1) (.rows (k :: cs))

variable {c : Cx} {s : Span} {d n : Nat} {seen : List Nat} {t : CTy}

def Missing (st : Check.St) (d : Nat) : Work → Prop
  | .type t => lay st d t = none
  | .fields ts => layAll st d ts = none
  | .rows cs => layCtors st d cs = none

/-- Every witnessed path really exhausts the layout. This direction
uses neither the scanner nor a recorded diagnostic. -/
theorem Exhausted.missing {st : Check.St} {job : Work} (h : Exhausted st d job) :
    Missing st d job := by
  induction h with
  | zero => rename_i job; cases job <;> rfl
  | record visible decl _ ih | variant visible decl _ ih =>
    simp only [Missing] at ih ⊢
    rw [lay,visible,decl]
    simp [ih,Bind.bind,Option.bind]
  | value _ ih | nextField _ ih | nextRow _ ih =>
    simp only [Missing] at ih ⊢
    first | rw [lay,ih] | rw [layAll,ih] | rw [layCtors,ih]
    all_goals simp [Bind.bind,Option.bind]; split <;> rfl
  | _ =>
    simp only [Missing] at *
    first | rw [lay] | rw [layAll] | rw [layCtors]
    simp_all [Bind.bind,Option.bind]

private theorem someArg {α β : Type} {a : Option α} {f : α → β}
    (bad : (a >>= fun x => some (f x)) = none) : a = none := by
  cases a <;> first | rfl | contradiction

private theorem shortPair {α β γ : Type} {a : Option α} {b : Option β} {f : α → β → γ}
    (bad : (a >>= fun x => b >>= fun y => some (f x y)) = none) : a = none ∨ b = none := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | contradiction

/-- The type walk completed. Invert the failed layout without assuming
that a child's diagnostic depth equals its remaining list fuel. -/
private theorem short (c : Cx) (s : Span) (d : Nat) :
    (∀ {n seen t}, explainLayout c s n seen t = .ok () →
      lay c.st d t = none → Exhausted c.st d (.type t)) ∧
    (∀ {n seen ts}, (∀ t ∈ ts, explainLayout c s n seen t = .ok ()) →
      layAll c.st d ts = none → Exhausted c.st d (.fields ts)) ∧
    (∀ {n seen cs}, (∀ k ∈ cs, ∀ f ∈ Check.Ctor.fields k,
      explainLayout c s n seen f.ty = .ok ()) →
      layCtors c.st d cs = none → Exhausted c.st d (.rows cs)) := by
  induction d with
  | zero => exact ⟨fun _ _ => .zero,fun _ _ => .zero,fun _ _ => .zero⟩
  | succ d ih =>
    obtain ⟨one,many,rows⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro n seen t ok bad
      cases n with
      | zero => contradiction
      | succ n =>
        cases t <;> rw [explainLayout] at ok
        case bv b w =>
          split at ok
          · rename_i widths
            simp at widths
            rcases widths with rfl | rfl | rfl | rfl <;> contradiction
          · contradiction
        all_goals rw [lay] at bad
        all_goals try contradiction
        case option => exact .option (one ok (someArg bad))
        case set => exact .set (one ok (someArg bad))
        case seq => exact .seq (one ok (someArg bad))
        case map =>
          obtain ⟨_,left,right⟩ := splitRun ok
          rcases shortPair bad with l | r
          · exact .key (one left l)
          · exact .value (one right r)
        case tuple => exact .tuple (many (members ok) (someArg bad))
        case def_ i =>
          cases visible : c.st.opaqueTys.contains i with
          | true => rw [visible] at bad; contradiction
          | false =>
            simp only [visible,Bool.false_eq_true,↓reduceIte] at bad ok
            cases cycle : seen.contains i with
            | true => rw [cycle] at ok; contradiction
            | false =>
              simp only [cycle,Bool.false_eq_true,↓reduceIte] at ok
              cases decl : c.st.types[i]? with
              | none => rw [decl] at ok; contradiction
              | some info =>
                obtain ⟨name,kind⟩ := info
                rw [decl] at ok bad
                cases kind with
                | abstract | atoms => contradiction
                | struct fs =>
                  obtain ⟨_,loop,_⟩ := splitRun ok
                  have fields := eachScan (f := fun f : Check.Field =>
                    explainLayout c s n (i :: seen) f.ty) loop
                  refine .record visible decl (many (n := n) (seen := i :: seen) ?_ (someArg bad))
                  intro t member
                  obtain ⟨f,item,rfl⟩ := List.mem_map.mp member
                  exact fields f item
                | variant cs =>
                  obtain ⟨_,loop,_⟩ := splitRun ok
                  have all := eachScan (f := fun k : Check.Ctor =>
                    forIn k.fields PUnit.unit fun f _ => do
                      explainLayout c s n (i :: seen) f.ty
                      pure (.yield PUnit.unit)) loop
                  refine .variant visible decl (rows (n := n) (seen := i :: seen) ?_ (someArg bad))
                  intro k member
                  exact eachScan (f := fun f : Check.Field =>
                    explainLayout c s n (i :: seen) f.ty) (all k member)
    · intro n seen ts ok bad
      cases ts with
      | nil => contradiction
      | cons t ts =>
        rw [layAll] at bad
        rcases shortPair bad with l | r
        · exact .field (one (ok t (.head _)) l)
        · exact .nextField (many (fun u item => ok u (.tail _ item)) r)
    · intro n seen cs ok bad
      cases cs with
      | nil => contradiction
      | cons k cs =>
        rw [layCtors] at bad
        rcases shortPair bad with l | r
        · refine .payload (many (n := n) (seen := seen) ?_ l)
          intro t member
          obtain ⟨f,item,rfl⟩ := List.mem_map.mp member
          exact ok k (.head _) f item
        · exact .nextRow (rows (fun v item => ok v (.tail _ item)) r)

theorem exhaustedOfWalk (walk : explainLayout c s n seen t = .ok ())
    (failed : lay c.st d t = none) : Exhausted c.st d (.type t) :=
  (short c s d).1 walk failed

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
