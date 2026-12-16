import Subject

namespace Probe273
open Pipeline TypedTLA

structure Row where
  key : String
  pred : Expr
  model : Model

def expected : Row := ⟨"S::safe", ReplayE.inv, ReplayE.scalarModel⟩

-- Check every non-request field first. Only the final branch can reject a crossed request.
def validate (r : Row) (request : String) : Except String Unit :=
  if r.key ≠ "S::safe" then .error "key"
  else if r.pred ≠ ReplayE.inv then .error "predicate"
  else if r.model.invs ≠ [r.pred] then .error "index"
  else if r.model ≠ ReplayE.scalarModel then .error "model"
  else if request ≠ r.key then .error "request"
  else .ok ()

theorem agreement {r : Row} {q : String} (h : validate r q = .ok ()) :
    q = "S::safe" ∧ r = expected := by
  rcases r with ⟨k, p, m⟩
  simp only [validate, ne_eq, ite_not] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  subst_vars
  exact ⟨rfl,rfl⟩

def Replayed (m : Model) : Prop :=
  m.GlobalC ∧ m.LocalC (.int 0) ∧
  ReplayE.PrefixOK m [.int 2,.int 0] ∧ IsTraceC m [.int 2,.int 0] ∧
  m.invs = [ReplayE.inv] ∧ m.ev (Model.env (.int 2)) ReplayE.inv = .ok (.bool false) ∧
  ¬ SafeC m

theorem replay_of_validate {r : Row} {q : String} (h : validate r q = .ok ()) :
    Replayed r.model := by
  rw [(agreement h).2]
  exact ReplayE.fixed

#print axioms agreement
#print axioms replay_of_validate

-- Project the actual model only after acceptance and identification both succeed.
def combine {α : Type} (accepted : Except String α)
    (identify : α → Except String (String × Expr)) (model : α → Model) : Except String Row :=
  match accepted with
  | .error e => .error ("accept failed " ++ e)
  | .ok t =>
    match identify t with
    | .error e => .error ("identity failed " ++ e)
    | .ok pair => .ok ⟨pair.1, pair.2, model t⟩

theorem of_projection {α : Type} (accepted : Except String α)
    (identify : α → Except String (String × Expr)) (model : α → Model)
    (h : combine accepted identify model = .ok expected) :
    ∃ t, accepted = .ok t ∧ identify t = .ok ("S::safe", ReplayE.inv) ∧
      model t = ReplayE.scalarModel ∧ Replayed (model t) := by
  cases accepted with
  | error e => contradiction
  | ok t =>
    cases hp : identify t with
    | error e => simp [combine, hp] at h
    | ok pair =>
      simp only [combine, hp, Except.ok.injEq] at h
      have hm : model t = ReplayE.scalarModel := congrArg Row.model h
      have hk : pair = ("S::safe", ReplayE.inv) := congrArg (fun r => (r.key,r.pred)) h
      refine ⟨t, rfl, hp.trans (congrArg Except.ok hk), hm, ?_⟩
      rw [hm]
      exact ReplayE.fixed

#print axioms of_projection
end Probe273
