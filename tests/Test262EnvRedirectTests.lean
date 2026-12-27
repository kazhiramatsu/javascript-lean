import Test262CompoundEnvCounter
import Test262UpdateEnvRedirect
import Test262Reflexivity

/-!
Small independently written controls for both source adapters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnvRedirect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.EnvRedirect.check
#print axioms JsProof.Test262.EnvRedirect.again_iff
#print axioms JsProof.Test262.EnvRedirect.same_result
#print axioms JsProof.Test262.EnvRedirect.predict_iff
#print axioms JsProof.Test262.EnvRedirect.differs
#print axioms JsProof.Test262.EnvRedirect.contrast
#print axioms JsProof.Test262.CompoundEnvCounter.check
#print axioms JsProof.Test262.CompoundEnvCounter.saved
#print axioms JsProof.Test262.CompoundEnvCounter.alternative
#print axioms JsProof.Test262.CompoundEnvCounter.Counterfactual.standard
#print axioms JsProof.Test262.UpdateEnvRedirect.check
#print axioms JsProof.Test262.UpdateEnvRedirect.saved
#print axioms JsProof.Test262.UpdateEnvRedirect.alternative
#print axioms JsProof.Test262.UpdateEnvRedirect.Counterfactual.standard

def compound (source : String) (actual : V) (message : String) : Bool :=
  match CompoundEnv.lexAll source with
  | .ok ts => (CompoundEnv.parse ts).any fun p =>
    p.check && CompoundEnvCounter.check ts p actual message
  | _ => false

def update (source : String) (actual : V) (message : String) : Bool :=
  match UpdateEnv.lexAll source with
  | .ok ts => (UpdateEnv.parse ts).any fun p =>
    p.check && UpdateEnvRedirect.check ts p actual message
  | _ => false

def verify (path expected marker : String) :=
  "if(" ++ path ++ "!==" ++ expected ++ "){throw new Test262Error('" ++ marker ++
    " saw '+(" ++ path ++ "));}"

def dropped (op result marker : String) :=
  "var x=3;var scope={get x(){delete this.x;return 6;}};with(scope){" ++ op ++ ";}" ++
  verify "scope.x" result marker ++ verify "x" "3" "#2:"

def shadowed (initial : String) :=
  "function testCompoundAssignment(){var x=9;var innerX=(function(){x-=(eval('var x=" ++
    initial ++ ";'),4);return x;})();" ++ verify "innerX" initial "#1:" ++
    verify "x" "5" "#2:" ++ "}testCompoundAssignment();"

def nested :=
  "var outerScope={x:10};var innerScope={get x(){delete this.x;return 8;}};" ++
  "with(outerScope){with(innerScope){++x;}}" ++ verify "innerScope.x" "9" "#1:" ++
  verify "outerScope.x" "10" "#2:"

def missing := "#1: saw undefined"

theorem xor : compound (dropped "x^=3" "5" "#1:") .undef missing = true := by kernel_rfl
theorem eval : compound (shadowed "2") (num 5) "#1: saw 5" = true := by kernel_rfl
theorem shifted : compound (dropped "x<<=1" "12" "#1:") .undef missing = true := by kernel_rfl
theorem prefix_op : update nested .undef missing = true := by kernel_rfl
theorem postfix_op : update (dropped "x--" "5" "#1:") .undef missing = true := by kernel_rfl
theorem same_value : compound (shadowed "5") (num 5) "#1: saw 5" = false := by kernel_rfl
theorem wrong_value : compound (shadowed "2") (num 2) "#1: saw 5" = false := by kernel_rfl
theorem wrong_label : update (dropped "x++" "7" "#2:") .undef "#2: saw undefined" =
    false := by kernel_rfl
theorem wrong_message : update nested .undef "#1: saw 9" = false := by kernel_rfl
theorem failed_standard : compound (dropped "x^=3" "6" "#1:") .undef missing = false := by kernel_rfl
end JsProof.Test262.EnvRedirect
