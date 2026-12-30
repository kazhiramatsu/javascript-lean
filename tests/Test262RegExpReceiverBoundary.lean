import Test262RegExpReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReceiver.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpReceiver.lexAll s | return false
  return (RegExpReceiver.parse ts).isSome

theorem excluded_arrow_break : admitted r#"for (var it of [0]) {assert.throws(TypeError,()
=>RegExp.prototype[Symbol.split].call(it));}"# = false := by kernel_rfl
theorem excluded_different_name : admitted r#"for (var it of [0]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.split].call(elsewhere));}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"for (var Symbol of [0]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.match].call(Symbol));}"# = false := by kernel_rfl
theorem excluded_missing_property : admitted r#"for (var it of [0]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.unknown].call(it));}"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"for (var it of [1,,3]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.match].call(it));}"# = false := by kernel_rfl
theorem excluded_object : admitted r#"for (var it of [{}]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.split].call(it));}"# = false := by kernel_rfl
theorem excluded_extra_arg : admitted r#"for (var it of [0]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.split].call(it, 1));}"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"for (var it of [0]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.split].call(it));}x()"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_arrow_break
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_different_name
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_missing_property
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_object
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_extra_arg
#print axioms JsProof.Test262.RegExpReceiver.Boundary.excluded_tail

end JsProof.Test262.RegExpReceiver.Boundary
