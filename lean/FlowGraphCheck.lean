import FlowInput
import UserProof

namespace CheckedFlow

theorem graph_result :
    JsProof.Flow.GraphResult FlowInput.files FlowInput.image UserProof.contracts :=
  JsProof.Flow.Verified.graph UserProof.checked FlowInput.binding

#print axioms FlowInput.binding
#print axioms CheckedFlow.graph_result

end CheckedFlow
