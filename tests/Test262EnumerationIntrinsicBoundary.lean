import Test262EnumerationIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EnumerationIntrinsic.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerationIntrinsic.lexAll s | return false
  return (EnumerationIntrinsic.parse ts).isSome

theorem excluded_alias : admitted r#"function trap(){throw new Test262Error("unused");}trap.values=Object.values;var global=Function("return this;")();alien.Object=trap;assert.sameValue(Object,trap);assert.sameValue(Object.values("xy").length,2);"# = false := by kernel_rfl
theorem excluded_method : admitted r#"function trap(){throw new Test262Error("unused");}Object.keys=trap;assert.sameValue(Object.values,trap);assert.sameValue(Object.entries({visible:5}).length,1);"# = false := by kernel_rfl
theorem excluded_wrong_argument : admitted r#"var pair={get left(){throw new RangeError("first");},get right(){throw new Test262Error("later");}};assert.throws(RangeError,function(){Object.values(other);});"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var pair={get left(){throw
new RangeError("first");},get right(){throw new Test262Error("later");}};assert.throws(RangeError,function(){Object.values(pair);});"# = false := by kernel_rfl
theorem excluded_copy_name : admitted r#"function trap(){throw new Test262Error("unused");}trap.entries=Object.values;var global=Function("return this;")();global.Object=trap;assert.sameValue(Object,trap);assert.sameValue(Object.values("xy").length,2);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var pair={get left(){throw new RangeError("first");},get left(){throw new Test262Error("later");}};assert.throws(RangeError,function(){Object.values(pair);});"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerationIntrinsic.Boundary.excluded_alias
#print axioms JsProof.Test262.EnumerationIntrinsic.Boundary.excluded_method
#print axioms JsProof.Test262.EnumerationIntrinsic.Boundary.excluded_wrong_argument
#print axioms JsProof.Test262.EnumerationIntrinsic.Boundary.excluded_newline
#print axioms JsProof.Test262.EnumerationIntrinsic.Boundary.excluded_copy_name
#print axioms JsProof.Test262.EnumerationIntrinsic.Boundary.excluded_duplicate
end JsProof.Test262.EnumerationIntrinsic.Boundary
