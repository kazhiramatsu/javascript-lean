import Test262PreventAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PreventAbrupt.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := PreventAbrupt.lexAll s | return false
  return (PreventAbrupt.parse ts).isSome

theorem excluded_after_throw : admitted r#"var shell=new Proxy({},{preventExtensions:function(){throw
new Test262Error();},});assert.throws(Test262Error,function(){Object.preventExtensions(shell);});"# = false := by kernel_rfl
theorem excluded_after_return : admitted r#"const surface=new Proxy({},{preventExtensions(){return
false;},});assert.throws(TypeError,()=>{Object.seal(surface);});"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"const surface=new Proxy({},{preventExtensions(){return false;},});assert.throws(TypeError,()
=>{Object.seal(surface);});"# = false := by kernel_rfl
theorem excluded_test_alias : admitted r#"const surface=new Proxy({},{preventExtensions(){return false;},});assert.throws(TypeError,()=>{Object.seal(other);});"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Object=new Proxy({},{preventExtensions(){return false;},});assert.throws(TypeError,()=>{Object.seal(Object);});"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"const surface=new Proxy({},{preventExtensions(){surface.x=0;return false;},});assert.throws(TypeError,()=>{Object.seal(surface);});"# = false := by kernel_rfl
theorem excluded_reflect : admitted r#"const surface=new Proxy({},{preventExtensions(){return false;},});assert.throws(TypeError,()=>{Reflect.preventExtensions(surface);});"# = false := by kernel_rfl
theorem excluded_leading : admitted r#"const surface=new Proxy({},{preventExtensions(){return false;},});assert.throws(TypeError,()=>{Object.seal(surface);});assert(false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_after_throw
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_after_return
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_test_alias
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_shadow
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_mutation
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_reflect
#print axioms JsProof.Test262.PreventAbrupt.Boundary.excluded_leading

end JsProof.Test262.PreventAbrupt.Boundary
