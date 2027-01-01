import FlowInput
import JFlowRequire

/-!
For an ordinary Flow input, derive the BigInt report and bind it to the
actual source. The diagnostics help locate unsupported syntax. They are
independent of the closed kernel equality that authorizes the report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace FlowIntegerInput
open JsProof.Flow JsProof.JSCert.FlowBridge Analyze

def depth := 256

run_cmd do
  for fn in FlowInput.program do
    let some t := ReadFormula.function depth fn
      | throwError "{fn.name} needs one supported numeric return expression within depth {depth}"
    if !Arguments.inScope fn t then
      throwError "{fn.name} reads a name outside its parameters"
    if !Integers.allowed t then
      throwError "{fn.name} needs BigInt literals and supported exponent and shift counts"

theorem supported : (analyze depth FlowInput.source).isSome = true := by
  unfold analyze
  rw [FlowInput.binding]
  kernel_rfl

def entries : Report := (analyze depth FlowInput.source).get supported

theorem complete : Analysis FlowInput.source depth entries :=
  Analyze.sound (Option.some_get supported).symm

theorem same : program entries = FlowInput.program :=
  Except.ok.inj (complete.binding.symm.trans FlowInput.binding)

theorem inferred : ModuleResult FlowInput.source FlowInput.program (specs entries) := by
  rw [← same]
  exact complete.certificate.checked

/-- Prove a caller-supplied list of contracts by stating the equations
on the inferred arithmetic for every function in declaration order. -/
theorem verified {cs : Contracts} (claims : Require.All FlowInput.program entries cs) :
    Verified FlowInput.program cs := by
  rw [← same] at claims ⊢
  have cert : Certificate.File FlowInput.source depth (program entries) cs :=
    ⟨complete.binding,complete.nonempty,complete.distinct,Require.aligned claims complete.complete⟩
  exact cert.verified

end FlowIntegerInput
