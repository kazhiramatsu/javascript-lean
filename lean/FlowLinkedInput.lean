import FlowInput
import JFlowObligations

/-! Certify every body, including private helpers, against the source
bound by FlowInput. The search only diagnoses failures. The equality
used for certification is checked independently by the kernel. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace FlowLinkedInput
open JsProof.Flow JsProof.JSCert.FlowBridge Assembly

def depth := 256

run_cmd do
  let table := discover depth FlowInput.program.length (m := FlowInput.program) []
  for fn in FlowInput.program do
    if (LinkCalls.procedure depth table fn).isNone then
      throwError "{fn.name} needs supported BigInt declarations, tests and a return on every path and resolved, unshadowed, acyclic calls with enough arguments"

theorem supported : accepts depth FlowInput.program = true := by kernel_rfl

def entries := collection supported

theorem inferred : ModuleResult FlowInput.source FlowInput.program (specs entries) :=
  (closed supported).result FlowInput.binding

/-- A separate contract can restrict the domain of any helper.
Every selected call must meet all preconditions at its entry heap. -/
theorem verified {cs : Contracts} (goals : Obligations.All cs entries cs) :
    Verified FlowInput.program cs :=
  Obligations.verified supported goals

theorem exact {cs : Contracts} :
    Obligations.All cs entries cs ↔ ModuleResult FlowInput.source FlowInput.program cs ∧
      Obligations.Domains FlowInput.program cs :=
  Obligations.exact FlowInput.binding supported

end FlowLinkedInput
