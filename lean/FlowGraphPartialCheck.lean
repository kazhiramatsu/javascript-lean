import FlowInput
import UserProof

namespace CheckedFlow

theorem graph_partial :
    JsProof.Flow.Partial.GraphResult FlowInput.files FlowInput.image UserProof.contracts :=
  JsProof.Flow.Partial.Checked.graph UserProof.checked FlowInput.binding

#print axioms FlowInput.binding
#print axioms CheckedFlow.graph_partial

end CheckedFlow
