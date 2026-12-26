import Test262AssignArray
import Test262Reflexivity

/-! Fail closed at unsupported grammar boundaries. Invalid Number inputs
to ArraySetLength are distinguished from sorted keys and ordinary names. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrayAssignments.Boundaries
open Objects Arrays Values

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem nan : asLength Number.nan = none := by kernel_rfl
theorem negative_zero : asLength Number.negZero = some 0 := by kernel_rfl
theorem positive_infinity : asLength Number.posInfinity = none := by kernel_rfl
theorem negative_infinity : asLength Number.negInfinity = none := by kernel_rfl
theorem fractional : asLength (.ofBits 0x3ff8000000000000) = none := by kernel_rfl
theorem subnormal : asLength (.ofBits 1) = none := by kernel_rfl
theorem under_one : asLength (.ofBits 0x3fefffffffffffff) = none := by kernel_rfl
theorem above_one : asLength (.ofBits 0x3ff0000000000001) = none := by kernel_rfl
theorem below_limit : asLength (.ofBits 0x41efffffffffffff) = none := by kernel_rfl
theorem highest : asLength (.ofNat 4294967295) = some 4294967295 := by kernel_rfl
theorem past_end : asLength (.ofNat 4294967296) = none := by kernel_rfl
theorem negative : asLength (.ofInt (-1)) = none := by kernel_rfl

theorem too_large : accepted "var target=[9007199254740993];" = false := by kernel_rfl
theorem reserved_name : accepted "var Object=[];" = false := by kernel_rfl
theorem trailing_source : accepted "var target=[]; target.push(1);" = false := by kernel_rfl
theorem duplicate : accepted "var shortObjectSource={1:7,\"1\":4};" = false := by kernel_rfl
theorem proto : accepted "var shortObjectSource={\"__proto__\":0};" = false := by kernel_rfl
theorem inherited : accepted "assert.sameValue(target[\"map\"],undefined);" = false := by kernel_rfl
theorem dynamic_guard : accepted "if (typeof Proxy !== 'object') {}" = false := by kernel_rfl
theorem nonstrict_guard : accepted "if (typeof Proxy != 'undefined') {}" = false := by kernel_rfl
theorem separated_guard : accepted "if (typeof Proxy ! == 'undefined') {}" = false := by kernel_rfl
theorem guard_tail : accepted "if (typeof Proxy !== 'undefined') {} var target=[];" = false :=
  by kernel_rfl
theorem unterminated_guard : accepted "if (typeof Proxy !== 'undefined') {" = false := by kernel_rfl

private def handler (line : String) :=
  "var accordionSource=new Proxy({},{ownKeys:function(){return" ++ line ++ "[];}});"

theorem break_lf : accepted (handler "\n") = false := by kernel_rfl
theorem break_cr : accepted (handler "\r") = false := by kernel_rfl
theorem break_crlf : accepted (handler "\r\n") = false := by kernel_rfl
theorem break_comment : accepted (handler "/*\r\n*/") = false := by kernel_rfl
theorem valid_comment : accepted (handler "/* space */") = true := by kernel_rfl

end JsProof.Test262.ArrayAssignments.Boundaries

#print axioms JsProof.Test262.ArrayAssignments.Boundaries.nan
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.negative_zero
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.positive_infinity
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.negative_infinity
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.fractional
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.subnormal
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.under_one
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.above_one
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.below_limit
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.highest
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.past_end
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.negative
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.too_large
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.reserved_name
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.trailing_source
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.duplicate
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.proto
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.inherited
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.dynamic_guard
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.nonstrict_guard
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.separated_guard
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.guard_tail
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.unterminated_guard
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.break_lf
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.break_cr
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.break_crlf
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.break_comment
#print axioms JsProof.Test262.ArrayAssignments.Boundaries.valid_comment
