import Test262DateAppearance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateAppearance.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateAppearance.lexAll s | return false
  return (DateAppearance.parse ts).isSome

theorem excluded_other_binding : admitted r#"Date.prototype.toString=Object.prototype.toString;
var d=new Date(1968,11);
assert.sameValue(f.toString(),"[object Date]");"# = false := by kernel_rfl
theorem excluded_missing_write : admitted r#"
var d=new Date(1968,11);
assert.sameValue(d.toString(),"[object Date]");"# = false := by kernel_rfl
theorem excluded_different_function : admitted r#"var t=new Date(2010,3);assert.sameValue(Object.prototype.toString.bind(t),"[object Date]");"# = false := by kernel_rfl
theorem excluded_extra_argument : admitted r#"var t=new Date(2010,3,0,0,0,0,0,1);assert.sameValue(Object.prototype.toString.call(t),"[object Date]");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date=new Date(2004,1); assert.sameValue(typeof Date,"object");"# = false := by kernel_rfl
theorem excluded_line_comment : admitted r#"var t=new Date(2010,3);assert.sameValue(Object.prototype.toString.call(t),"[object Date]"); invalid;"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateAppearance.Boundary.excluded_other_binding
#print axioms JsProof.Test262.DateAppearance.Boundary.excluded_missing_write
#print axioms JsProof.Test262.DateAppearance.Boundary.excluded_different_function
#print axioms JsProof.Test262.DateAppearance.Boundary.excluded_extra_argument
#print axioms JsProof.Test262.DateAppearance.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateAppearance.Boundary.excluded_line_comment

end JsProof.Test262.DateAppearance.Boundary
