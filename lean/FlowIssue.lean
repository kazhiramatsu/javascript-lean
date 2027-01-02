import FlowInput
import UserProof

/-! This output proposes two indices. The final theorem checks the
concrete indices against the counterexample and the source binding. -/
namespace CheckedFlow
open JsProof.Flow.Conditions

def label : Issue → String
  | .precondition => "precondition"
  | .postcondition => "postcondition"
  | .divergence => "divergence"

#eval IO.println (toString (UserProof.entry : Nat) ++ " " ++ label UserProof.issue)

end CheckedFlow
