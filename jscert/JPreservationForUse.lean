import JPreservationForCorrection
import JPreservationEquivalence

/-! End-to-end check on a direct source for statement, in both modes. -/
namespace JsProof.JSCert.Typed.Invariant.ForLoop.Reference
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem initial_repair (cfg : Input) (strict : Bool) :
    let st := F.state_initial_0
    let cx := Script.Global.entry strict
    let before := Judgment.stat st cx statement (jumped st)
    let after := Judgment.stat st cx statement (consumed st)
    Derives cfg before ∧ Derives cfg after ∧ ¬Execution.Derives cfg before ∧
      Execution.Derives cfg after ∧ InputOK after ∧ OutputOK after ∧
      ∀ o, Execution.Derives cfg (.stat st cx statement o) ↔ o = consumed st := by
  obtain ⟨before,after,denied,det,input,output⟩ :=
    fixed_and_preserved (st := F.state_initial_0) (cx := Script.Global.entry strict)
      (execution_projects cfg) initial_typed_state (Script.Global.entry_context strict)
  exact ⟨before,after,denied,det.run,input,output,fun _ => det.iff⟩

end JsProof.JSCert.Typed.Invariant.ForLoop.Reference
