import FlowInput
import UserProof

namespace CheckedFlow
open JsProof.Flow.Conditions

theorem module_refutation :
    Refutation FlowInput.source FlowInput.program UserProof.contracts ENTRY_SLOT .ISSUE_KIND :=
  Counterexample.for_source UserProof.counterexample FlowInput.binding

#print axioms FlowInput.binding
#print axioms CheckedFlow.module_refutation

end CheckedFlow
