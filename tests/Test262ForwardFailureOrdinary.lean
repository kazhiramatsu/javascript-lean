import Test262ForwardFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardFailure.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardFailure.lexAll s | none
  let c ← ForwardFailure.parse ts
  return ForwardFailure.check false c

theorem member : checked r#"assert.throws(TypeError,function(){Function.prototype.apply.call(/item/,null,[]);}); assert.throws(TypeError,function(){Function.prototype.apply.call(false,{},[]);}); "# = some true := by kernel_rfl
theorem conditional_branch : checked r#"var matcher = (/alpha/); if (typeof matcher === "function") { Function.prototype.call.call(matcher,undefined,"u"); } else { try {Function.prototype.bind.call(matcher,undefined); throw new Test262Error("first" + "second");} catch(thrown) { assert(thrown instanceof TypeError,"category"); } }"# = some true := by kernel_rfl
theorem reflect_case : checked r#"assert.throws(TypeError,function(){Reflect.apply(null, 3, []);}); assert.throws(TypeError,function(){Reflect.apply({},2,[]);}); "# = some true := by kernel_rfl

#print axioms JsProof.Test262.ForwardFailure.Ordinary.member
#print axioms JsProof.Test262.ForwardFailure.Ordinary.conditional_branch
#print axioms JsProof.Test262.ForwardFailure.Ordinary.reflect_case

end JsProof.Test262.ForwardFailure.Ordinary
