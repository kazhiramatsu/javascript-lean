import Test262StringGetMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGetMethod.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringGetMethod.lexAll s | return false
  return (StringGetMethod.parse ts).isSome

theorem excluded_jump : admitted r#"function build(token){return
{[Symbol.search]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".search(build(item)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"function build(token){return {[Symbol.search]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".search(build(r)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function build(token){return {[Symbol.search]:token,toString(){return "b";}};}  for(let build of [undefined]){assert.sameValue("ababa".search(build(build)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = false := by kernel_rfl
theorem excluded_misplaced : admitted r#"function build(token){return {[Symbol.match]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".search(build(item)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"function build(arg){return {[Symbol.search]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".search(build(item)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"function build(token){return {[Symbol.search]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".search(build(item)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));} done();"# = false := by kernel_rfl
theorem excluded_extra_param : admitted r#"function build(token){return {[Symbol.search]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".search(build(item,0)), 1);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_jump
#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_binding
#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_misplaced
#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_scope
#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_unrelated
#print axioms JsProof.Test262.StringGetMethod.Boundary.excluded_extra_param

end JsProof.Test262.StringGetMethod.Boundary
