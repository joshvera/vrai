import BakerySafety
import ModelResolveControls

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

-- Disable W2's ticket check. The initializer, including its iinv
-- filter and the tie rule used in before, is unchanged.
def bypass := Machine.Controls.change bakery "step" fun f =>
  match f.body with
  | .mk ss (.mk (.match_ x arms) e) sp =>
    let changed := arms.map fun
      | .mk p (.mk (.block (.mk [q@(.let_ ..),.require (.mk _ s) r] t b)) u) a =>
        Surface.Arm.mk p (.mk (.block (.mk [q,.require (.mk (.bool true) s) r] t b)) u) a
      | arm => arm
    {f with body := .mk ss (.mk (.match_ x changed) e) sp}
  | _ => f

def broken : Checked bypass "two_procs" := (produce bypass "two_procs").get (by decide +kernel)

def owner : Cell := ⟨1,false,false,false,0,true,.cs⟩
def waiter : Cell := ⟨1,false,false,true,0,true,.w2⟩
def tie := state owner waiter
def skipped := state owner {waiter with pc := .w1, pending := false}
def both := state owner {waiter with pc := .cs, pending := false}
def path := [both,skipped,tie]

def maps (v : Val) : List Val := match v with
  | .pair n (.pair f (.pair u (.pair h (.pair q p)))) => [n,f,u,h,q,p]
  | _ => []

theorem same_start : broken.source.initial = tickets.source.initial ∧
    tickets.source.starts tie ∧ broken.source.starts tie := by
  have e : broken.source.entry = tickets.source.entry := by kernel_rfl
  have eq : broken.source.initial = tickets.source.initial := by
    rw [Source.initial,e]; kernel_rfl
  have ok : witness tickets.source.size tickets.source.entry (fun _ => none) (maps tie) =
      some tie := by decide +kernel
  have start : tickets.source.starts tie := witness_sound ok
  exact ⟨eq,start,by rwa [Source.starts,eq]⟩

theorem bad_steps :
    broken.source.follows tie skipped ∧ broken.source.follows skipped both ∧
    ¬ tickets.source.follows tie skipped ∧
    (∀ v ∈ path, (broken.source.successors v).2 = false) ∧
    broken.source.observations tie = [B true,B true,B true] ∧
    broken.source.observations skipped = [B true,B true,B false] ∧
    broken.source.observations both = [B true,B false,B false] := by
  simp [Source.follows,path]
  decide +kernel

theorem bypass_fails : Prepared broken
    ["N","MAX_NAT"] ["n_is_natural","max_nat_is_natural"] ["mutual_exclusion","iinv"] 1 false ∧
    broken.source.trace path ∧ IsTrace broken.model path ∧ ¬ tickets.source.trace path ∧
    broken.Clean [skipped,tie] ∧ ¬ broken.source.safe ∧ ¬ Safe broken.model := by
  obtain ⟨one,two',no,faults,initObs,skipObs,_⟩ := bad_steps
  have tr : broken.source.trace path := ⟨⟨same_start.2.2,one⟩,two'⟩
  have bad : ¬ broken.source.safe := by
    intro h
    have reach : Reachable broken.source.starts broken.source.follows skipped :=
      .step (.init same_start.2.2) (.inl one)
    have ok := (h.2.2.2 skipped reach).2.1
    simp [skipObs,B] at ok
  refine ⟨prepare _ (by decide +kernel),tr,(broken.trace_iff _).mpr tr,
    fun testPath => no testPath.1.2,?_,bad,fun ok => bad (broken.safe_iff.mp ok)⟩
  have ha : broken.source.assumptions = [B true,B true] := by kernel_rfl
  refine ⟨by simp [ha,B],by rw [same_start.1]; exact starts.1,
    fun v hv => faults v (List.mem_cons_of_mem _ hv),?_,?_⟩
  · simp [skipObs,initObs,B]
  · simp [initObs,B]

#print axioms same_start
#print axioms bad_steps
#print axioms bypass_fails
end F0029.Cohort.Bakery
