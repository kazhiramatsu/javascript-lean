import Test262AssignmentEnv
import Test262Reflexivity

/-!
Small controls for capture, deletion, shadowing and direct eval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
#print axioms JsProof.Objects.Assignment.Env.fixed
#print axioms JsProof.Objects.Assignment.Env.before_missing
#print axioms JsProof.Objects.Assignment.Env.strict_missing
#print axioms JsProof.Objects.Assignment.Env.implicit_global
#print axioms JsProof.Test262.AssignmentEnv.lexAll
#print axioms JsProof.Test262.AssignmentEnv.parse
#print axioms JsProof.Test262.AssignmentEnv.Read.inner
#print axioms JsProof.Test262.AssignmentEnv.Program.check
#print axioms JsProof.Test262.AssignmentEnv.effect_iff
#print axioms JsProof.Test262.AssignmentEnv.declared
#print axioms JsProof.Test262.AssignmentEnv.choose_iff
#print axioms JsProof.Test262.AssignmentEnv.execute_iff
#print axioms JsProof.Test262.AssignmentEnv.Plan.Saved.executed
#print axioms JsProof.Test262.AssignmentEnv.Plan.Saved.no_repeat
#print axioms JsProof.Test262.AssignmentEnv.Plan.Saved.recreated
#print axioms JsProof.Test262.AssignmentEnv.frame_store
#print axioms JsProof.Test262.AssignmentEnv.Plan.Saved.created
#print axioms JsProof.Test262.AssignmentEnv.Plan.Saved.eval
#print axioms JsProof.Test262.AssignmentEnv.run_iff
#print axioms JsProof.Test262.AssignmentEnv.check_iff
#print axioms JsProof.Test262.AssignmentEnv.Passed.unique
#print axioms JsProof.Test262.AssignmentEnv.pass
#print axioms JsProof.Test262.AssignmentEnv.no_strict_script

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def compare (path expected : String) :=
  "if(" ++ path ++ "!==" ++ expected ++ "){throw new Test262Error('got '+(" ++ path ++ "));}"

def drop (inside outside : String) := "var x=15;var scope={x:7};with(scope){x=(delete scope.x,8);}" ++
  compare "scope.x" inside ++ compare "x" outside

theorem single : accepted (drop "8" "15") = true := by kernel_rfl
theorem lexical : accepted ("function testFunction(){" ++ drop "8" "15" ++
  "}testFunction();") = true := by kernel_rfl
theorem nested : accepted ("var outerScope={x:6};var innerScope={x:4};with(outerScope){" ++
    "with(innerScope){x=(delete innerScope.x,5);}}" ++ compare "innerScope.x" "5" ++
    compare "outerScope.x" "6") = true := by kernel_rfl
theorem wrong_slot : accepted (drop "undefined" "8") = false := by kernel_rfl
theorem original_slot : accepted (drop "7" "15") = false := by kernel_rfl

def insertion (seen : String) := "function testAssignment(){var x=3;var scope={};" ++
  "with(scope){x=(scope.x=4,9);}" ++ compare "scope.x" seen ++ compare "x" "9" ++ "}testAssignment();"
theorem inserted : accepted (insertion "4") = true := by kernel_rfl
theorem redirected : accepted (insertion "9") = false := by kernel_rfl

def declaration (source inner outer : String) :=
  "function testAssignment(){var x=3;var innerX=(function(){x=(eval('" ++ source ++
  "'),7);return x;})();" ++ compare "innerX" inner ++ compare "x" outer ++ "}testAssignment();"
theorem uninitialized : accepted (declaration "var x;" "undefined" "7") = true := by kernel_rfl
theorem initialized : accepted (declaration "var x=4;" "4" "7") = true := by kernel_rfl
theorem wrong_eval : accepted (declaration "var x=4;" "7" "3") = false := by kernel_rfl
theorem strict_eval : accepted (declaration "\"use strict\";var x=4;" "4" "7") = false := by
  kernel_rfl
theorem extra_effect : accepted (declaration "var x=4;x=8;" "4" "7") = false := by kernel_rfl
theorem other_name : accepted (declaration "var z=4;" "4" "7") = false := by kernel_rfl
theorem lexical_eval : accepted (declaration "let x=4;" "4" "7") = false := by kernel_rfl
end JsProof.Test262.AssignmentEnv
