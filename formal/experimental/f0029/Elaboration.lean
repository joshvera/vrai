import Source

namespace F0029

/-- A checked occurrence. The index fixes the original operand, lexical
context and result. Field labels and the callee have been resolved. -/
inductive Evidence : Scope Kind → Term → Kind → Type where
  | num : Evidence Γ (.num z) .int
  | flag : Evidence Γ (.flag b) .bool
  | localVar : Γ x = some t → Evidence Γ (.name x) t
  | bind : Evidence Γ a u → Evidence (put Γ x u) b t → Evidence Γ (.bind x a b) t
  | window : Evidence Γ a .int → Evidence Γ b .int → Evidence Γ (.window a b) .window
  | first : Evidence Γ e .window → Evidence Γ (.field e "lo") .int
  | second : Evidence Γ e .window → Evidence Γ (.field e "hi") .int
  | positive : Evidence Γ e .int → Evidence Γ (.call "positive" e) .bool
  | join : Evidence Γ c .bool → Evidence Γ a t → Evidence Γ b t →
      Evidence Γ (.branch c a b) t

abbrev Inferred (Γ : Scope Kind) (e : Term) := Σ t, Evidence Γ e t

def expect {Γ e} (t : Kind) (r : Option (Inferred Γ e)) : Option (Evidence Γ e t) := do
  let ⟨actual, v⟩ ← r
  if h : actual = t then some (h ▸ v) else none

def elaborate (Γ : Scope Kind) : (e : Term) → Option (Inferred Γ e)
  | .num _ => some ⟨_, .num⟩
  | .flag _ => some ⟨_, .flag⟩
  | .name x =>
    match h : Γ x with
    | none => none
    | some t => some ⟨t, .localVar h⟩
  | .bind x a b => do
    let ⟨u, rhs⟩ ← elaborate Γ a
    let ⟨t, body⟩ ← elaborate (put Γ x u) b
    return ⟨t, .bind rhs body⟩
  | .window a b => do
    let lo ← expect .int (elaborate Γ a)
    let hi ← expect .int (elaborate Γ b)
    return ⟨_, .window lo hi⟩
  | .field e key => do
    let w ← expect .window (elaborate Γ e)
    if h : key = "lo" then return ⟨.int, h.symm ▸ Evidence.first w⟩
    else if h : key = "hi" then return ⟨.int, h.symm ▸ Evidence.second w⟩
    else none
  | .call fn e => do
    let x ← expect .int (elaborate Γ e)
    if h : fn = "positive" then return ⟨.bool, h.symm ▸ Evidence.positive x⟩
    else none
  | .branch c a b => do
    let test ← expect .bool (elaborate Γ c)
    let ⟨t, yes⟩ ← elaborate Γ a
    let no ← expect t (elaborate Γ b)
    return ⟨t, .join test yes no⟩

variable {Γ : Scope Kind} {e : Term} {t : Kind}

theorem Evidence.valid (w : Evidence Γ e t) : Valid Γ e t := by
  induction w with
  | num => exact .num
  | flag => exact .flag
  | localVar h => exact .name h
  | bind _ _ ha hb => exact .bind ha hb
  | window _ _ ha hb => exact .window ha hb
  | first _ h => exact .lo h
  | second _ h => exact .hi h
  | positive _ h => exact .positive h
  | join _ _ _ hc ha hb => exact .branch hc ha hb

@[simp] theorem expect_self (w : Evidence Γ e t) :
    expect t (some ⟨t, w⟩) = some w := by simp [expect]

/-- Admission starts at the source rules. No successful check is assumed. -/
theorem Valid.complete (h : Valid Γ e t) :
    ∃ w : Evidence Γ e t, elaborate Γ e = some ⟨t, w⟩ := by
  induction h with
  | num => exact ⟨.num, rfl⟩
  | flag => exact ⟨.flag, rfl⟩
  | name hit =>
    refine ⟨.localVar hit, ?_⟩
    rw [elaborate]
    split
    · rename_i miss
      rw [hit] at miss
      contradiction
    · rename_i found
      cases Option.some.inj (found.symm.trans hit)
      rfl
  | bind _ _ ia ib =>
    obtain ⟨a, ha⟩ := ia
    obtain ⟨b, hb⟩ := ib
    exact ⟨.bind a b, by simp [elaborate, ha, hb]⟩
  | window _ _ ia ib =>
    obtain ⟨a, ha⟩ := ia
    obtain ⟨b, hb⟩ := ib
    exact ⟨.window a b, by simp [elaborate, ha, hb]⟩
  | lo _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨.first a, by simp [elaborate, ha]⟩
  | hi _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨.second a, by simp [elaborate, ha]⟩
  | positive _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨.positive a, by simp [elaborate, ha]⟩
  | branch _ _ _ ic ia ib =>
    obtain ⟨c, hc⟩ := ic
    obtain ⟨a, ha⟩ := ia
    obtain ⟨b, hb⟩ := ib
    exact ⟨.join c a b, by simp [elaborate, hc, ha, hb]⟩

end F0029
