import Test262StringIntrinsicCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIntrinsicCall.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringIntrinsicCall.lexAll s | none
  let c ← StringIntrinsicCall.parse ts
  return StringIntrinsicCall.check c

theorem mixed : checked r#"assert.throws(TypeError,function(){String.prototype.toString.call({});});assert.throws(TypeError,function(){String.prototype.valueOf.call([]);});assert.throws(TypeError,function(){String.prototype.toString.call(false);});assert.throws(TypeError,function(){String.prototype.toString.call(11);});assert.throws(TypeError,function(){String.prototype.toString.call(undefined);});assert.throws(TypeError,function(){String.prototype.toString.call(null);});assert.sameValue(String.prototype.toString.call('A'),'A');"# = some true := by kernel_rfl
theorem boxes : checked r#"assert.sameValue(String.prototype.valueOf.call(new String()),'');assert.sameValue(String.prototype.toString.call(new String('Ab')),'Ab');"# = some true := by kernel_rfl
theorem other_brands : checked r#"assert.throws(TypeError,function(){String.prototype.toString.call(12n);});assert.throws(TypeError,function(){String.prototype.valueOf.call(Symbol('v'));});"# = some true := by kernel_rfl
theorem contents : checked r#"assert.throws(TypeError,function(){String.prototype.toString.call(['x']);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringIntrinsicCall.Ordinary.mixed
#print axioms JsProof.Test262.StringIntrinsicCall.Ordinary.boxes
#print axioms JsProof.Test262.StringIntrinsicCall.Ordinary.other_brands
#print axioms JsProof.Test262.StringIntrinsicCall.Ordinary.contents

end JsProof.Test262.StringIntrinsicCall.Ordinary
