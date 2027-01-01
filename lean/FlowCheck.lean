import FlowInput
import UserProof

namespace CheckedFlow

theorem module_result :
    JsProof.Flow.ModuleResult FlowInput.source FlowInput.program UserProof.contracts :=
  JsProof.Flow.Verified.result UserProof.checked FlowInput.binding

#print axioms FlowInput.binding
#print axioms CheckedFlow.module_result

end CheckedFlow
