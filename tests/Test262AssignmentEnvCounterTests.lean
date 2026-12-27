import Test262AssignmentEnvCounter
import Test262Reflexivity

/-!
Synthetic tests only. The specification must still pass before
checking a first-error projection under the different binding choice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnvCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.AssignmentEnvCounter.check
#print axioms JsProof.Test262.AssignmentEnvCounter.predict
#print axioms JsProof.Test262.AssignmentEnvCounter.again_iff
#print axioms JsProof.Test262.AssignmentEnvCounter.same_rhs
#print axioms JsProof.Test262.AssignmentEnvCounter.first_iff
#print axioms JsProof.Test262.AssignmentEnvCounter.predict_iff
#print axioms JsProof.Test262.AssignmentEnvCounter.differs
#print axioms JsProof.Test262.AssignmentEnvCounter.alternative
#print axioms JsProof.Test262.AssignmentEnvCounter.Counterfactual.standard

def predicts (source : String) (actual : V) (message : String) : Bool :=
  match AssignmentEnv.lexAll source with
  | .ok ts => (AssignmentEnv.parse ts).any fun p => p.check && check ts p actual message
  | _ => false

def compare (path expected marker : String) :=
  "if(" ++ path ++ "!==" ++ expected ++ "){throw new Test262Error('" ++ marker ++
    " actual '+(" ++ path ++ "));}"

def drop (marker : String) :=
  "var x=3;var scope={x:4};with(scope){x=(delete scope.x,6);}" ++
  compare "scope.x" "6" marker ++ compare "x" "3" "#2:"

def inserted :=
  "function testAssignment(){var x=9;var scope={};with(scope){x=(scope.x=6,1);}" ++
  compare "scope.x" "6" "#1:" ++ compare "x" "1" "#2:" ++ "}testAssignment();"

def declaration (init expected : String) :=
  "function testAssignment(){var x=5;var innerX=(function(){x=(eval('var x" ++ init ++
  ";'),1);return x;})();" ++ compare "innerX" expected "#1:" ++ compare "x" "1" "#2:" ++
    "}testAssignment();"

theorem deleted : predicts (drop "#1:") .undef "#1: actual undefined" = true := by kernel_rfl
theorem created : predicts inserted (num 1) "#1: actual 1" = true := by kernel_rfl
theorem declared : predicts (declaration "" "undefined") (num 1) "#1: actual 1" = true := by kernel_rfl
theorem initialized : predicts (declaration "=7" "7") (num 1) "#1: actual 1" = true := by kernel_rfl
theorem different_error : predicts (drop "#1:") .undef "#2: actual undefined" = false := by kernel_rfl
theorem different_value : predicts inserted (num 6) "#1: actual 1" = false := by kernel_rfl
theorem wrong_first : predicts (drop "#3:") .undef "#3: actual undefined" = false := by kernel_rfl
theorem same_branch : predicts (declaration "=1" "1") (num 1) "#1: actual 1" = false := by kernel_rfl
end JsProof.Test262.AssignmentEnvCounter
