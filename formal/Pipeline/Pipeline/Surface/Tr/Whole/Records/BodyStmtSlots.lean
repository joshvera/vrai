import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuard

/-! F0019, #440. The source spelling of a checker slot is unrestricted.
A generated temporary is fresh by its role and lexical depth. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA

def slot (c : Cx) (role : String) (depth : Nat) : Var :=
  generated role (":" ++ toString depth ++ ":" ++ c.fn)

private def escaped (c : Char) : List Char :=
  if c == '.' then ['%', 'd'] else if c == '%' then ['%', '%'] else [c]

private theorem digits (n : Nat) :
    (toString n).toList.flatMap escaped = Nat.toDigits 10 n := by
  rw [Nat.toString_eq_repr,Nat.toList_repr]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simp [escaped]
    · rw [List.flatMap_append,ih _ (by omega)]
      simp [escaped]

theorem generatedDepth {role : String} {i j : Nat}
    (eq : generated role (toString i) = generated role (toString j)) : i = j := by
  let quote := fun (s : String) => String.ofList (s.toList.flatMap escaped)
  change "$" ++ quote role ++ quote (toString i) = "$" ++ quote role ++ quote (toString j) at eq
  have h := congrArg String.toList ((String.append_right_inj _).mp eq)
  simp only [quote,String.toList_ofList,digits] at h
  simpa using congrArg (fun xs => Nat.ofDigitChars 10 xs 0) h

private theorem outsideDigits {ch : Char} (all : ∀ i : Fin 10, ch ≠ Nat.digitChar i.val)
    (n : Nat) : ch ∉ Nat.toDigits 10 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    have digit := all ⟨n % 10,Nat.mod_lt n (by decide)⟩
    change ch ≠ Nat.digitChar (n % 10) at digit
    split
    · rw [Nat.mod_eq_of_lt (by assumption)] at digit
      simp [digit]
    · simp [ih (n / 10) (by omega),digit]

theorem payload_ne_type (i j : Nat) :
    generated "typePayload" (toString i) ≠ generated "type" (toString j) := by
  intro eq
  let quote := fun (s : String) => String.ofList (s.toList.flatMap escaped)
  change "$" ++ quote "typePayload" ++ quote (toString i) =
    "$" ++ quote "type" ++ quote (toString j) at eq
  have h := congrArg String.toList eq
  simp only [String.toList_append,quote,String.toList_ofList,digits] at h
  have present : 'P' ∈ "$".toList ++ "typePayload".toList.flatMap escaped ++ Nat.toDigits 10 i :=
    List.mem_append_left _ (by decide)
  rw [h] at present
  exact (List.mem_append.mp present).elim (by decide) (outsideDigits (by decide) _)

private theorem depthPrefix (xs ys : List Char) (free : ':' ∉ xs) :
    (xs ++ ':' :: ys).takeWhile (· != ':') = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at free
    simp [Ne.symm free.1,ih free.2]

/-- A quantified binder can change the function namespace. The
decimal depth ends at the first colon in either namespace. -/
theorem slotDepth {c other : Cx} {role : String} {i j : Nat}
    (eq : slot c role i = slot other role j) : i = j := by
  let quote := fun (s : String) => String.ofList (s.toList.flatMap escaped)
  change "$" ++ quote role ++ quote (":" ++ toString i ++ ":" ++ c.fn) =
    "$" ++ quote role ++ quote (":" ++ toString j ++ ":" ++ other.fn) at eq
  have h := congrArg String.toList ((String.append_right_inj _).mp eq)
  simp only [quote,String.toList_ofList,String.toList_append,List.flatMap_append,digits,
    List.append_assoc,List.append_cancel_left_eq] at h
  have same := congrArg (fun xs => List.takeWhile (· != ':') xs) h
  change (Nat.toDigits 10 i ++ ':' :: c.fn.toList.flatMap escaped).takeWhile (· != ':') =
    (Nat.toDigits 10 j ++ ':' :: other.fn.toList.flatMap escaped).takeWhile (· != ':') at same
  rw [depthPrefix _ _ (outsideDigits (by decide) _),
      depthPrefix _ _ (outsideDigits (by decide) _)] at same
  simpa using congrArg (fun xs => Nat.ofDigitChars 10 xs 0) same

theorem slotRoles {c : Cx} {r s : String} {i j : Nat}
    (left : r = "l" ∨ r = "p") (right : s = "l" ∨ s = "p" ∨ s = "tuple")
    (eq : slot c r i = slot c s j) : r = s := by
  have first := congrArg (fun v : String => v.toList[1]?) eq
  rcases left with rfl | rfl <;> rcases right with rfl | rfl | rfl <;> try rfl
  all_goals
    simp only [slot,generated,String.toList_append] at first
    cases first

/-- No live receiver or local occupies a slot for a future scrutinee or
payload. Tuple aliases may still refer to *earlier* scrutinees. -/
def Spare (c : Cx) : Prop :=
  ∀ r, r = "l" ∨ r = "p" → ∀ j, c.tempDepth ≤ j →
    c.self ≠ some (slot c r j) ∧ ∀ x, (x,slot c r j) ∉ c.locals

theorem Spare.deeper {c : Cx} (h : Spare c) : Spare c.deeper :=
  fun r hr j le => h r hr j (Nat.le_trans (Nat.le_succ _) le)

theorem Spare.bind {c : Cx} (h : Spare c) (x : String) : Spare (c.bind x) := by
  intro r hr j le
  obtain ⟨self,locals⟩ := h r hr j le
  refine ⟨self,?_⟩
  intro y hit
  rcases List.mem_cons.mp hit with eq | old
  · exact generated_ne_source _ _ _ _ (congrArg Prod.snd eq)
  · exact locals _ old

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
