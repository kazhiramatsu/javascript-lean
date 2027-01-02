import FlowAnnexScriptRun
import Test262AnnexScriptIssued

/-!
For every policy, including policies reading the poststate, both
executability and the entire final state are invariant. In the terminal
case the alternative result is an actual callable value in the final
global binding. Returning it is a diagnostic policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexScriptComposition
open Objects Flow.Linear AnnexScript
open AnnexEval (State Home V Form Block Command Slot Name Outcome)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff step step_iff series)
variable {home : Home} {cs xs ys : AnnexEval.Code} {prior value : Option V} {policy : Policy}
  {s t u : State} {strict flag : Bool} {p : AnnexScript.Program}


open AnnexEvalComposition (get get_eq invoke invoke_eq)
variable {r : State}

theorem resume_result (done : Trace (resume p prior) s value t) (other : Option V) :
    ∃ out, Trace (resume p other) s out t := by
  have frame : (p.resume (prior,s)).2 = (p.resume (other,s)).2 := by
    unfold AnnexScript.Program.resume
    cases p.slot <;> rfl
  have checks := AnnexEvalComposition.run_iff.mpr (resume_iff.mp done)
  rw [frame] at checks
  obtain ⟨_,alt⟩ := AnnexEvalComposition.changePolicy checks AnnexEvalComposition.carry
    (p.resume (other,s)).1
  exact ⟨_,resume_iff.mpr (AnnexEvalComposition.run_iff.mp alt)⟩

theorem replace (done : Trace (execute policy p) {} value r) (next : Policy) :
    ∃ out, Trace (execute next p) {} out r := by
  obtain ⟨s,t,⟨_,u⟩,a,b,c,d⟩ := execute_stages.mp done
  obtain ⟨v,alt⟩ := change c next none
  obtain ⟨_,finish⟩ := resume_result d v
  exact ⟨_,execute_stages.mpr ⟨s,t,(v,u),a,b,alt,finish⟩⟩

theorem invariant (next : Policy) :
    (∃ v, Trace (execute policy p) {} v r) ↔ ∃ v, Trace (execute next p) {} v r :=
  ⟨fun ⟨_,h⟩ => replace h next,fun ⟨_,h⟩ => replace h policy⟩

theorem state (a : Trace (execute policy p) {} value r)
    {other : Policy} {w : Option V} (b : Trace (execute other p) {} w t) : r = t := by
  obtain ⟨_,same⟩ := replace a other
  exact (AnnexEvalComposition.unique same b).2

theorem agreement (done : Trace (execute standard p) {} value r) (ok : p.switch = false) :
    Trace (execute published p) {} value r := by
  obtain ⟨_,_,_,stages⟩ := execute_stages.mp done
  exact execute_iff.mpr ((stages_iff.mp stages).agree ok)

def Escapes (p : AnnexScript.Program) (r : State) (i : Nat) (v : V) :=
  Trace (execute published p) {} (some (.object i)) r ∧
  i < r.functions.heap.nodes.length ∧ Trace (get .global .f) r (.object i) r ∧
  Trace (invoke (.object i)) r v r

theorem diagnosis (done : Trace (execute standard p) {} value r)
    (valid : p.valid = true) (flag : p.switch = true) (final : direct p.body false = true) :
    ∃ i v, Escapes p r i v := by
  obtain ⟨_,_,_,stages⟩ := execute_stages.mp done
  obtain ⟨i,v,alt,kept⟩ := (stages_iff.mp stages).diagnose valid flag
  have identity : AnnexEval.get r .global .f = some (.object i) :=
    (alt.identity valid flag final).symm
  have returns : AnnexEval.invoke r (.object i) = some v := kept.2
  refine ⟨i,v,execute_iff.mpr alt,kept.1,?_,?_⟩
  · rw [Trace,trace_iff,get_eq,identity];rfl
  · rw [Trace,trace_iff,invoke_eq,returns];rfl

theorem distinct {i : Nat} {v : V} (escape : Escapes p r i v) :
    ¬ Trace (execute published p) {} (some .undef) t := by
  intro h
  cases (AnnexEvalComposition.unique escape.1 h).1

end JsProof.Test262.AnnexScriptComposition
