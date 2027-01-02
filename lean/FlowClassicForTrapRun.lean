import FlowClassicForTrapHandler

/-!
Drive the loop and catch its actual exception on one VM. Neither a
normal exit nor a different error can supply a handler result. Every
successful report exposes the exact stage, cost and pre-handler state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForTrapComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Answer finishAt continue_iff)
open ClassicForTrap (Setup Work Slots nextCount setBody)
open ForOf (Fault Exit Scalar)
open Values (Text)
variable {c : ClassicForTrap.Code} {n : Nat} {r : ClassicFor.Final World}
open ClassicForTrap (Guard catchValue)
variable {p : ClassicForTrap.Program} {s t : World} {x : Scalar} {slots : Slots}


def run (p : ClassicForTrap.Program) (tests : Nat) : Code World Report :=
  (finishAt (compile p.code) [] tests).bind (handler p)

theorem run_iff {phase : ClassicFor.Phase} :
    Trace (run p n) {} (phase,x,slots) t ↔
      ∃ r, Execution (compile p.code) [] n {} r ∧
        r.phase = phase ∧ catchValue r = some (x,slots) ∧
        Harness.strict x.datum p.expected.datum = true ∧ p.guard.Holds slots ∧ r.state = t := by
  rw [run,continue_iff]
  exact exists_congr fun _ => and_congr Iff.rfl handled

theorem exact_report {phase : ClassicFor.Phase}
    (ran : Trace (run p n) {} (phase,x,slots) t) :
    n = p.code.cost ∧ phase = p.code.stage ∧ x = p.code.reason ∧ slots = p.code.store ∧
      t = p.code.result.state := by
  obtain ⟨r,tr,rfl,thrown,_,_,rfl⟩ := run_iff.mp ran
  obtain ⟨rfl,rfl⟩ := exact_cost.mp tr
  rw [ClassicForTrap.caught] at thrown
  cases thrown
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def Observed (p : ClassicForTrap.Program) :=
  ∃ n report state, Trace (run p n) {} report state

theorem observed_iff : Observed p ↔ ClassicForTrap.Observed p := by
  constructor
  · rintro ⟨n,⟨phase,x,slots⟩,t,tr⟩
    obtain ⟨r,front,_,caught,valid,guarded,_⟩ := run_iff.mp tr
    exact ⟨n,r,x,slots,(execution_iff (models _)).mp front,caught,valid,guarded⟩
  · rintro ⟨n,r,x,slots,front,caught,valid,guarded⟩
    exact ⟨n,(r.phase,x,slots),r.state,run_iff.mpr
      ⟨r,(execution_iff (models _)).mpr front,rfl,caught,valid,guarded,rfl⟩⟩

end JsProof.Test262.ClassicForTrapComposition
