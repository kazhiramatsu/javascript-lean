import FlowSpecs
import Test262Reflexivity

/-! Right-associative exponentiation, signed zero, huge exponents and mixed operands. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PowerTests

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

theorem pow_right :
    observe "function go(){return 2n ** 2n ** 3n === 256n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_left_group :
    observe "function go(){return (2n ** 2n) ** 3n === 64n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_mult :
    observe "function go(){return 2n * 3n ** 2n * 2n === 36n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_remainder :
    observe "function go(){return 21n % 2n ** 4n === 5n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_minus :
    observe "function go(){return (-2n) ** 3n === -8n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_not :
    observe "function go(){return -(2n ** 2n) === -4n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_minus_right :
    observe "function go(){return 2n ** -1n;}" =
      .done (.error .rangeError) := by kernel_rfl

theorem pow_neg_zero :
    observe "function go(){return 0n ** -1n;}" =
      .done (.error .rangeError) := by kernel_rfl

theorem pow_zero_zero :
    observe "function go(){return 0n ** 0n === 1n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_zero :
    observe "function go(){return 0n ** 9223372036854775808n === 0n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_unit :
    observe "function go(){return 1n ** 12345678901234567890n === 1n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_neg_even :
    observe "function go(){return (-1n) ** 1000000n === 1n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_neg_odd :
    observe "function go(){return (-1n) ** 1000001n === -1n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_zero_string :
    observe "function go(){return '10' ** '0' === 1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_huge :
    observe "function go(){return 2n ** 4097n;}" =
      .blocked "binary conversion" := by kernel_rfl

theorem pow_pre :
    observe "function go(){let i=1n; return ++i ** 3n === 8n && i===2n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_post :
    observe "function go(){let i=3n; return i++ ** 2n === 9n && i===4n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_right_post :
    observe "function go(){let i=3n; return 2n ** i-- === 8n && i===2n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_lex_set :
    observe "function go(){let i=2n; return (i **= 3n)===8n && i===8n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_same_set :
    observe "function go(){let i=3n; return (i **= i++) === 27n && i===27n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_nested_set :
    observe "function go(){let i=2n; let j=3n; i **= j **= 2n; return i===512n && j===9n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_mixed_left :
    observe "function go(){return 1n ** 0;}" =
      .done (.error .typeError) := by kernel_rfl

theorem pow_mixed_right :
    observe "function go(){return 1 ** 0n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem pow_nz :
    observe "function go(){return Object.is((-0) ** 3, -0) && Object.is((-0) ** 2,0);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_zero_inv :
    observe "function go(){return Object.is((-0) ** -3,-Infinity) && 0 ** -4 === Infinity;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_not_num :
    observe "function go(){return NaN ** 0 === 1 && Object.is(0 ** NaN,NaN);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_nan :
    observe "function go(){return Object.is((-1) ** 0.5,NaN) && Object.is((-1) ** Infinity,NaN);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_infinity :
    observe "function go(){return (-Infinity) ** 3 === -Infinity && Object.is(Infinity ** -2,0);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_approx :
    observe "function go(){return 2 ** 3;}" =
      .blocked "binary conversion" := by kernel_rfl

end JsProof.Flow.PowerTests

#print axioms JsProof.Flow.PowerTests.pow_right
#print axioms JsProof.Flow.PowerTests.pow_left_group
#print axioms JsProof.Flow.PowerTests.pow_mult
#print axioms JsProof.Flow.PowerTests.pow_remainder
#print axioms JsProof.Flow.PowerTests.pow_minus
#print axioms JsProof.Flow.PowerTests.pow_not
#print axioms JsProof.Flow.PowerTests.pow_minus_right
#print axioms JsProof.Flow.PowerTests.pow_neg_zero
#print axioms JsProof.Flow.PowerTests.pow_zero_zero
#print axioms JsProof.Flow.PowerTests.pow_zero
#print axioms JsProof.Flow.PowerTests.pow_unit
#print axioms JsProof.Flow.PowerTests.pow_neg_even
#print axioms JsProof.Flow.PowerTests.pow_neg_odd
#print axioms JsProof.Flow.PowerTests.pow_zero_string
#print axioms JsProof.Flow.PowerTests.pow_huge
#print axioms JsProof.Flow.PowerTests.pow_pre
#print axioms JsProof.Flow.PowerTests.pow_post
#print axioms JsProof.Flow.PowerTests.pow_right_post
#print axioms JsProof.Flow.PowerTests.pow_lex_set
#print axioms JsProof.Flow.PowerTests.pow_same_set
#print axioms JsProof.Flow.PowerTests.pow_nested_set
#print axioms JsProof.Flow.PowerTests.pow_mixed_left
#print axioms JsProof.Flow.PowerTests.pow_mixed_right
#print axioms JsProof.Flow.PowerTests.pow_nz
#print axioms JsProof.Flow.PowerTests.pow_zero_inv
#print axioms JsProof.Flow.PowerTests.pow_not_num
#print axioms JsProof.Flow.PowerTests.pow_nan
#print axioms JsProof.Flow.PowerTests.pow_infinity
#print axioms JsProof.Flow.PowerTests.pow_approx
