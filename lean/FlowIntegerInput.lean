import FlowLinkedInput

/-!
Compatibility interface for arithmetic proofs that use Require.All.
A module with calls can use FlowLinkedInput directly. The old analyzer
is required to succeed only when consuming its report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace FlowIntegerInput
open JsProof.Flow JsProof.JSCert.FlowBridge Analyze

def depth := FlowLinkedInput.depth

def entries : Report := (analyze depth FlowInput.source).getD []

def Supported := (analyze depth FlowInput.source).isSome = true

theorem supported (ok : Supported := by
    unfold FlowIntegerInput.Supported JsProof.JSCert.FlowBridge.Analyze.analyze
    rw [FlowInput.binding]
    kernel_rfl) : (analyze depth FlowInput.source).isSome = true := ok

theorem complete (ok : Supported := by exact FlowIntegerInput.supported) :
    Analysis FlowInput.source depth entries := by
  apply Analyze.sound
  unfold entries
  cases hit : analyze depth FlowInput.source with
  | none =>
    unfold Supported at ok
    rw [hit] at ok
    cases ok
  | some => rfl

theorem same (ok : Supported := by exact FlowIntegerInput.supported) : program entries = FlowInput.program :=
  Except.ok.inj ((complete ok).binding.symm.trans FlowInput.binding)

theorem inferred (ok : Supported := by exact FlowIntegerInput.supported) :
    ModuleResult FlowInput.source FlowInput.program (specs entries) := by
  rw [← same ok]
  exact (complete ok).certificate.checked

theorem verified {cs : Contracts} (claims : Require.All FlowInput.program entries cs)
    (ok : Supported := by exact FlowIntegerInput.supported) : Verified FlowInput.program cs := by
  rw [← same ok] at claims ⊢
  have report := complete ok
  have cert : Certificate.File FlowInput.source depth (program entries) cs :=
    ⟨report.binding,report.nonempty,report.distinct,Require.aligned claims report.complete⟩
  exact cert.verified

end FlowIntegerInput
