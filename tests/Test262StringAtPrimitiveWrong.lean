import Test262StringAtPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAtPrimitive.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringAtPrimitive.lexAll s | none
  let c ← StringAtPrimitive.parse ts
  return StringAtPrimitive.check c

theorem wrong_callable : checked r#"assert.sameValue(typeof String.prototype.at,'function');let line='UV';assert.sameValue(line.at(function(){}),'V','unit');"# = some false := by kernel_rfl
theorem wrong_result : checked r#"assert.sameValue(typeof String.prototype.at,'function');let line='';assert.sameValue(line.at(function(){}),'','unit');"# = some false := by kernel_rfl
theorem wrong_type : checked r#"assert.sameValue(typeof String.prototype.at,'object');let line='AZ';assert.sameValue(line.at([]),'A','unit');assert.sameValue(line.at(true),'Z','unit');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringAtPrimitive.Wrong.wrong_callable
#print axioms JsProof.Test262.StringAtPrimitive.Wrong.wrong_result
#print axioms JsProof.Test262.StringAtPrimitive.Wrong.wrong_type

end JsProof.Test262.StringAtPrimitive.Wrong
