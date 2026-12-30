import Test262StringAtPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAtPrimitive.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringAtPrimitive.lexAll s | return false
  return (StringAtPrimitive.parse ts).isSome

theorem excluded_different : admitted r#"assert.sameValue(typeof String.prototype.at,'function');let line='UV';assert.sameValue(other.at(function(){}),'U','unit');"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"assert.sameValue(typeof String.prototype.at,'function');let line='UV';assert.sameValue(line.at(()=>{}),'U','unit');"# = false := by kernel_rfl
theorem excluded_captured : admitted r#"assert.sameValue(typeof String.prototype.at,'function');let line='UV';assert.sameValue(line.at(function(){return x;}),'U','unit');"# = false := by kernel_rfl
theorem excluded_populated : admitted r#"assert.sameValue(typeof String.prototype.at,'function');let line='AZ';assert.sameValue(line.at([1]),'A','unit');assert.sameValue(line.at(true),'Z','unit');"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(typeof String.prototype.at,'function');let line='AZ';assert.sameValue(line.at([]),'A','unit');assert.sameValue(line.at(true),'Z','unit');void 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringAtPrimitive.Boundary.excluded_different
#print axioms JsProof.Test262.StringAtPrimitive.Boundary.excluded_arrow
#print axioms JsProof.Test262.StringAtPrimitive.Boundary.excluded_captured
#print axioms JsProof.Test262.StringAtPrimitive.Boundary.excluded_populated
#print axioms JsProof.Test262.StringAtPrimitive.Boundary.excluded_trailing

end JsProof.Test262.StringAtPrimitive.Boundary
