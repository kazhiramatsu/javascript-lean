import Test262StringGetMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGetMethod.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringGetMethod.lexAll s | none
  let c ← StringGetMethod.parse ts
  return StringGetMethod.check .same c

theorem wrong_missing : checked r#"function build(token){return {[Symbol.search]:token,toString(){return "b";}};}  for(let item of [null]){assert.sameValue("ababa".search(build(item)), 1);} for(let r of [null]){assert.throws(TypeError,()=>"ok".search(build(r)));}"# = some false := by kernel_rfl
theorem wrong_tail : checked r#"function build(token){return {[Symbol.replace]:token,toString(){return "b";}};}  for(let item of [undefined]){assert.sameValue("ababa".replace(build(item), "z"), "abaza");} for(let r of [{}]){assert.throws(TypeError,()=>"ok".replace(build(r)));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringGetMethod.Wrong.wrong_missing
#print axioms JsProof.Test262.StringGetMethod.Wrong.wrong_tail

end JsProof.Test262.StringGetMethod.Wrong
