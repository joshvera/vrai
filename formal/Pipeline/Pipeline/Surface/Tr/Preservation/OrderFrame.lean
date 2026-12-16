import Pipeline.Surface.Tr.Preservation.Actions
import Pipeline.IR.Model

/-! # Experimental #249, lexical stores and fresh IR slots

The source stack is innermost first. A shadow leaves its predecessor's
slot intact. Only the nearest binding is visible to a path. Self is
already in scope but is never an entry in this integer stack.
-/
namespace Pipeline.Surface.Tr.Fragment.Preservation.Ordered
open TypedTLA
open Pipeline.IR (Scope)

abbrev Store := List (String × Int)

def Slots (cx : Cx) (xs : Store) (σ : Scope) :=
  ∀ z i, xs.lookup z = some i → ∃ l, σ.find (cx.name z) = some l

def Values (cx : Cx) (xs : Store) (η : ValEnv) :=
  ∀ z i, xs.lookup z = some i → i64 i = true ∧ η (cx.name z) = some (.int i)

def Stored (cx : Cx) (xs : Store) (σ : Scope) (env : SpockIR.Env) :=
  ∀ z i l, xs.lookup z = some i → σ.find (cx.name z) = some l →
    i64 i = true ∧ env[l]? = some (.int i)

/-- No frame-size premise is needed for the old binding-free case. -/
def Capacity (N : Nat) (σ : Scope) (room : Nat) := 0 < room → σ.length + room ≤ N
def Sized (N room : Nat) (env : SpockIR.Env) := 0 < room → env.size = N

variable {cx : Cx} {xs : Store} {σ : Scope} {η : ValEnv} {env : SpockIR.Env}

theorem Slots.push (h : Slots cx xs σ) (x : String) (i : Int) :
    Slots (cx.bind x) ((x,i)::xs) (some (cx.name x)::σ) := by
  intro z j eq
  by_cases same : z = x
  · subst z; exact ⟨σ.length, by simp [Scope.find,Cx.name,Cx.bind,Cx.bindVar]⟩
  have ne : cx.name x ≠ cx.name z := by simp [Cx.name,Ne.symm same]
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr same] at eq
  change ∃ l, Scope.find (cx.name z) (some (cx.name x)::σ) = some l
  simpa [Scope.find,ne] using h z j eq

theorem Values.push (h : Values cx xs η) (x : String) {i : Int} (fits : i64 i = true) :
    Values (cx.bind x) ((x,i)::xs) (η.extend (cx.name x) (.int i)) := by
  intro z j eq
  change _ ∧ η.extend _ _ (cx.name z) = _
  by_cases same : z = x
  · subst z; simp at eq; subst j; simp [ValEnv.extend,fits]
  have ne : cx.name z ≠ cx.name x := by simp [Cx.name,same]
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr same] at eq
  simpa [ValEnv.extend,ne] using h z j eq

theorem Stored.push (h : Stored cx xs σ env) (x : String) {i : Int} (fits : i64 i = true)
    (space : σ.length < env.size) :
    Stored (cx.bind x) ((x,i)::xs) (some (cx.name x)::σ) (env.put σ.length (.int i)) := by
  intro z j l eq slot
  change Scope.find (cx.name z) (some (cx.name x)::σ) = some l at slot
  by_cases same : z = x
  · subst z; simp at eq; subst j
    simp [Scope.find] at slot
    subst l
    simp [SpockIR.Env.put,Array.set!,space,fits]
  have ne : cx.name x ≠ cx.name z := by simp [Cx.name,Ne.symm same]
  simp [Scope.find,ne] at slot
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr same] at eq
  rw [Pipeline.IR.EnvRel.get_put_ne _ (Scope.find_lt slot)]
  exact h z j l eq slot

/-- A missing input keeps the field-free theorems independent of the
receiver. A present input must survive every lexical write in slot zero. -/
def SelfSlot (input : Option Int) (σ : Scope) :=
  ∀ n, input = some n → σ.find "self" = some 0

def SelfValue (input : Option Int) (η : ValEnv) :=
  ∀ n, input = some n → i64 n = true ∧ η "self" = some (.int n)

def SelfStored (input : Option Int) (env : SpockIR.Env) :=
  ∀ n, input = some n → i64 n = true ∧ env[0]? = some (.int n)

variable {input : Option Int} {x : String}

theorem SelfSlot.push (h : SelfSlot input σ) (dst : x ≠ "self") :
    SelfSlot input (some x::σ) := by
  intro n hn
  simpa [Scope.find,dst] using h n hn

theorem SelfValue.push (h : SelfValue input η) (dst : x ≠ "self") (i : Int) :
    SelfValue input (η.extend x (.int i)) := by
  intro n hn
  simpa [ValEnv.extend,Ne.symm dst] using h n hn

theorem SelfStored.push (h : SelfStored input env) (slot : SelfSlot input σ) (w : SpockIR.Val) :
    SelfStored input (env.put σ.length w) := by
  intro n hn
  rw [Pipeline.IR.EnvRel.get_put_ne _ (Scope.find_lt (slot n hn))]
  exact h n hn

end Pipeline.Surface.Tr.Fragment.Preservation.Ordered
