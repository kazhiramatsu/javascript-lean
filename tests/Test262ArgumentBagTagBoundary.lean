import Test262ArgumentBagTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentBagTag.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentBagTag.lexAll s | return false
  return (ArgumentBagTag.parse ts).isSome

theorem excluded_return_line : admitted r#"var output={}; var observed=false; var Build=function(){return
arguments;}; var descriptors=new Build(); Object.defineProperty(descriptors,"datum",{get:function(){ observed=("[object Arguments]"===Object.prototype.toString.call(this)); return {}; }, enumerable:true}); Object.defineProperties(output,descriptors); assert(observed,"unexpected getter receiver");"# = false := by kernel_rfl
theorem excluded_callee : admitted r#"var output={}; var observed=false; var Build=function(){return arguments;}; var descriptors=new Build(); Object.defineProperty(descriptors,"callee",{get:function(){ observed=("[object Arguments]"===Object.prototype.toString.call(this)); return {}; }, enumerable:true}); Object.defineProperties(output,descriptors); assert(observed,"unexpected getter receiver");"# = false := by kernel_rfl
theorem excluded_wrong_self : admitted r#"var output={}; var observed=false; var Build=function(){return arguments;}; var descriptors=new Build(); Object.defineProperty(descriptors,"datum",{get:function(){ observed=("[object Arguments]"===Object.prototype.toString.call(output)); return {}; }, enumerable:true}); Object.defineProperties(output,descriptors); assert(observed,"unexpected getter receiver");"# = false := by kernel_rfl
theorem excluded_not_enumerable : admitted r#"var output={}; var observed=false; var Build=function(){return arguments;}; var descriptors=new Build(); Object.defineProperty(descriptors,"datum",{get:function(){ observed=("[object Arguments]"===Object.prototype.toString.call(this)); return {}; }, enumerable:false}); Object.defineProperties(output,descriptors); assert(observed,"unexpected getter receiver");"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentBagTag.Boundary.excluded_return_line
#print axioms JsProof.Test262.ArgumentBagTag.Boundary.excluded_callee
#print axioms JsProof.Test262.ArgumentBagTag.Boundary.excluded_wrong_self
#print axioms JsProof.Test262.ArgumentBagTag.Boundary.excluded_not_enumerable

end JsProof.Test262.ArgumentBagTag.Boundary
