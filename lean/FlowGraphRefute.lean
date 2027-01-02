import FlowInput
import UserProof

namespace CheckedFlow
open JsProof.Flow.Conditions

theorem graph_refutation :
    GraphRefutation FlowInput.files FlowInput.image UserProof.contracts ENTRY_SLOT .ISSUE_KIND :=
  Counterexample.graph UserProof.counterexample FlowInput.binding

#print axioms FlowInput.binding
#print axioms CheckedFlow.graph_refutation

end CheckedFlow
