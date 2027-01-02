import FlowInput
import UserProof

namespace CheckedFlow

theorem module_partial :
    JsProof.Flow.Partial.ModuleResult FlowInput.source FlowInput.program UserProof.contracts :=
  JsProof.Flow.Partial.Checked.result UserProof.checked FlowInput.binding

#print axioms FlowInput.binding
#print axioms CheckedFlow.module_partial

end CheckedFlow
