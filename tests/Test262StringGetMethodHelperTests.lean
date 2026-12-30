import Test262StringGetMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGetMethod.HelperTests

private def checked (k : Helper) (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let c ← parse ts
  return check k c

theorem deep : checked .deepEqual r#"function build(token){return {[Symbol.match]:token,toString(){return "b";}};} var result=["b"]; result.index=1; result.input="ababa"; result.groups=undefined; for(let item of [null,undefined]){assert.deepEqual("ababa".match(build(item)), result);} for(let r of [1,true,Symbol.iterator,"x",{},[]]){assert.throws(TypeError,()=>"ok".match(build(r)));}"# = some true := by kernel_rfl
#print axioms JsProof.Test262.StringGetMethod.HelperTests.deep
theorem compare : checked .compareArray r#"function build(token){return {[Symbol.split]:token,toString(){return "b";}};}  for(let item of [null]){assert.compareArray("ababa".split(build(item)), ["a","a","a"]);} for(let r of [{}, []]){assert.throws(TypeError,()=>"ok".split(build(r)));}"# = some true := by kernel_rfl
#print axioms JsProof.Test262.StringGetMethod.HelperTests.compare
theorem wrong_deep : checked .deepEqual r#"function build(token){return {[Symbol.match]:token,toString(){return "b";}};} var result=["a"]; result.index=1; result.input="ababa"; result.groups=undefined; for(let item of [undefined]){assert.deepEqual("ababa".match(build(item)), result);} for(let r of [true]){assert.throws(TypeError,()=>"ok".match(build(r)));}"# = some false := by kernel_rfl
#print axioms JsProof.Test262.StringGetMethod.HelperTests.wrong_deep
theorem wrong_compare : checked .compareArray r#"function build(token){return {[Symbol.split]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.compareArray("ababa".split(build(item)), ["a","a"]);} for(let r of [false]){assert.throws(TypeError,()=>"ok".split(build(r)));}"# = some false := by kernel_rfl
#print axioms JsProof.Test262.StringGetMethod.HelperTests.wrong_compare
theorem wrong_kind : checked .same r#"function build(token){return {[Symbol.split]:token,toString(){return "b";}};}  for(let item of [null]){assert.compareArray("ababa".split(build(item)), ["a","a","a"]);} for(let r of [{}, []]){assert.throws(TypeError,()=>"ok".split(build(r)));}"# = some false := by kernel_rfl
#print axioms JsProof.Test262.StringGetMethod.HelperTests.wrong_kind

end JsProof.Test262.StringGetMethod.HelperTests
