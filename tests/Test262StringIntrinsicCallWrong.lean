import Test262StringIntrinsicCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIntrinsicCall.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringIntrinsicCall.lexAll s | none
  let c ← StringIntrinsicCall.parse ts
  return StringIntrinsicCall.check c

theorem unexpected_ok : checked r#"assert.throws(TypeError,function(){String.prototype.toString.call('nine');});"# = some false := by kernel_rfl
theorem unequal : checked r#"assert.sameValue(String.prototype.valueOf.call(new String('B')),'b');"# = some false := by kernel_rfl
theorem late : checked r#"assert.throws(TypeError,function(){String.prototype.toString.call(null);});assert.throws(TypeError,function(){String.prototype.valueOf.call(new String('x'));});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringIntrinsicCall.Wrong.unexpected_ok
#print axioms JsProof.Test262.StringIntrinsicCall.Wrong.unequal
#print axioms JsProof.Test262.StringIntrinsicCall.Wrong.late

end JsProof.Test262.StringIntrinsicCall.Wrong
