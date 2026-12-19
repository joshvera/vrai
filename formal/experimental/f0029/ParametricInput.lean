import InductionSelect
import Pipeline.SymEval
import Std.Data.String.ToNat
namespace F0029.Induction.Run
open Machine TypedTLA
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 750000
set_option Elab.async false

-- Specialize the selected raw graph, retaining all declaration and
-- request evidence only after both selections and resolution agree.
def header := (Frame.select request.1 request.2).toOption.get (by decide +kernel)

def withLabels (xs : List Ident) : Graph :=
  { request.1 with files := request.1.files.map fun f =>
    { f with ast := ⟨f.ast.items.map fun
      | .model m =>
        if m.name.text == request.2 then
          .model {m with entries := m.entries.map fun
            | .atoms a old s => .atoms a (if a.text == header.carrier.text then xs else old) s
            | e => e}
        else .model m
      | i => i⟩ } }

def frame (xs : List Ident) : Frame.Input :=
  {checked.source.frame.header with domains := [⟨header.carrier,xs,header.atomSpan⟩]}

theorem fromGraph (xs : List Ident) :
    Frame.selectInput (withLabels xs) request.2 = some (frame xs) := by kernel_rfl

theorem plan (xs : List Ident) (nd : distinct (xs.map Ident.text) = true)
    (ne : xs.isEmpty = false) :
    (resolveInput (withLabels xs) request.2 (frame xs)).toOption = some checked.source.plan := by
  have e : resolveInput (withLabels xs) request.2 (frame xs) =
      need .declarations (do
        guard (true && !xs.isEmpty && distinct (xs.map Ident.text))
        pure checked.source.plan) := by kernel_rfl
  rw [e, ne, nd]
  rfl

-- The original spelling fixes the label stem. Keep the original
-- span at each old position, and use the enclosing span for new ones.
def stem := ((header.labels.headD header.carrier).text.dropEnd 1).toString
def label (i : Nat) : Ident :=
  ⟨stem ++ (i+1).repr, (header.labels[i]?.map Ident.span).getD header.atomSpan⟩
def labels (n : Nat) := (List.range n).map label
def graphAt (n : Nat) := withLabels (labels n)

def declarationsIn (g : Graph) : List String :=
  g.files.flatMap fun f => f.ast.items.flatMap fun
    | .type t => t.name.text :: (match t.def_ with
      | .variant cs => cs.map (·.name.text)
      | _ => [])
    | .struct t => t.name.text :: t.fields.map (·.name.text)
    | .impl d => d.items.flatMap fun f =>
      f.name.text :: f.params.map fun | .mk x _ _ => x.text
    | .model m => [m.name.text]
    | _ => []

theorem fresh (i : Nat) : (label i).text ∉ declarationsIn request.1 := by
  have excluded : (declarationsIn request.1).all
      (fun x => !((x.toList.drop stem.length).all Char.isDigit)) = true := by kernel_rfl
  intro h
  have no := List.all_eq_true.mp excluded _ h
  have suffix : (label i).text.toList.drop stem.length = (i+1).repr.toList := by
    change (stem ++ (i+1).repr).toList.drop stem.length = _
    rw [String.toList_append, ← String.length_toList (s := stem), List.drop_left]
  have allDigits : (i+1).repr.toList.all Char.isDigit = true := by
    rw [List.all_eq_true, Nat.toList_repr]
    exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp only [suffix, allDigits, Bool.not_true, Bool.false_eq_true] at no

theorem count (n : Nat) : (labels n).length = n := by simp [labels]

theorem names (n : Nat) : distinct ((labels n).map Ident.text) = true := by
  simp only [distinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, labels, List.map_map]
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [label]
  · rw [List.Nodup, List.pairwise_map]
    apply List.nodup_range.imp
    intro a b ne eq
    apply ne
    exact Nat.succ.inj (Nat.repr_injective ((String.append_right_inj stem).mp eq))

theorem original : graphAt header.labels.length = request.1 := by kernel_rfl

-- Avoid reducing the whole checked graph when transporting evidence.
def reindex (c : Checked g name) (sel : Frame.Selected g' name)
    (same : (resolveInput g' name sel.header).toOption = some c.source.plan)
    (claims : sel.header.invs = c.source.frame.header.invs)
    (closed : sel.header.assumptions = c.source.frame.header.assumptions) : Checked g' name :=
  let src : Source g' name :=
    ⟨sel,c.source.plan,c.source.invs,c.source.assumes,same,
      by rw [claims]; exact c.source.origins,
      by rw [closed]; exact c.source.closedOrigins⟩
  let d := c.proof
  ⟨src,⟨d.init,d.next,d.helpers,d.functions,d.methods,d.constants,d.ranges,
    d.assumptions,d.predicates,d.invs⟩⟩

theorem populated (n : Nat) (pos : 0 < n) : (labels n).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, count]
  exact pos

def instanceAtSize (n : Nat) (pos : 0 < n) : Checked (graphAt n) request.2 :=
  reindex checked (g' := graphAt n) ⟨frame (labels n), fromGraph _⟩
    (plan _ (names n) (populated n pos)) (by kernel_rfl) (by kernel_rfl)

theorem instanceSize (n : Nat) (pos : 0 < n) : (instanceAtSize n pos).source.size = n := by
  exact count n

theorem selectedAt (n : Nat) : (graphAt n).models.contains request.2 = true := by kernel_rfl

structure Exact (c : Checked (graphAt n) request.2) : Prop where
  init : c.source.frame.header.init = checked.source.frame.header.init
  next : c.source.frame.header.next = checked.source.frame.header.next
  body : c.source.plan = checked.source.plan
  refs : c.source.frame.header.invs = checked.source.frame.header.invs
  single : c.source.frame.header.invs.length = 1
  slot : c.source.index 0 = 0
  checks : c.model.invs.length = 1
  unconditional : c.source.frame.header.assumptions = .absent
  terminal : c.source.frame.header.deadlock = false

theorem exactAt (n : Nat) (pos : 0 < n) : Exact (instanceAtSize n pos) := by
  constructor <;> kernel_rfl

theorem admitted (n : Nat) (pos : 0 < n) :
    produce (graphAt n) request.2 = some (instanceAtSize n pos) := produce_complete _

#eval (request.2, header.labels.map Ident.text, header.init.key, header.next.key,
  header.invs.map Frame.Ref.key)
run_cmd audit ``admitted
run_cmd audit ``original
run_cmd audit ``fresh
end F0029.Induction.Run
