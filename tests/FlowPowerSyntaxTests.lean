import FlowSpecs
import Test262Reflexivity

/-! Exponentiation requires an UpdateExpression on the left. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PowerSyntaxTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem pow_syntax_neg :
    observe "function go(){return -2n ** 2n;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_pos :
    observe "function go(){return +x ** 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_bang :
    observe "function go(){return !true ** 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_typeof :
    observe "function go(){return typeof 1 ** 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_void :
    observe "function go(){return void 0 ** 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_delete :
    observe "function go(){let o={x:0};return delete o.x ** 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_double_minus :
    observe "function go(){return - -2 ** 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_neg_chain :
    observe "function go(){return 2 ** -2 ** 3;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_wrong_target :
    observe "function go(){let o={};o?.x **= 2;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_missing_rhs :
    observe "function go(){let x=2n;x **=;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_split :
    observe "function go(){return 2n * * 2n;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_assign_target :
    observe "function go(){return 2n ** 3n **= 2n;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_sequence_unary :
    observe "function go(){return !(-2n) ** 3n;}" =
      .parsedError := by kernel_rfl

theorem pow_syntax_right_missing :
    observe "function go(){return 2n **;}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.PowerSyntaxTests

#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_neg
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_pos
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_bang
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_typeof
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_void
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_delete
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_double_minus
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_neg_chain
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_wrong_target
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_missing_rhs
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_split
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_assign_target
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_sequence_unary
#print axioms JsProof.Flow.PowerSyntaxTests.pow_syntax_right_missing
