import Test262PrototypeInstance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeInstance.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := PrototypeInstance.lexAll s | none
  let c ← PrototypeInstance.parse ts
  return PrototypeInstance.check c

theorem unseen_name : checked r#"var Maker = function() { this.beta = 7; }; var instance = new Maker; assert.sameValue(typeof Object.prototype.hasOwnProperty, 'function'); assert.sameValue(typeof instance.hasOwnProperty, 'function'); assert(!instance.hasOwnProperty("yellow")); assert(!!instance.hasOwnProperty("alpha"));"# = some false := by kernel_rfl
theorem inherited : checked r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, 'function'); var base = { wing:'red' }; function Bird(name){ this.tail = name } Bird.prototype = base; var hawk = new Bird("short"); assert.sameValue(typeof hawk.propertyIsEnumerable, 'function'); assert(!!hawk.propertyIsEnumerable("tail")); assert(!!hawk.propertyIsEnumerable("wing"));"# = some false := by kernel_rfl
theorem wrong_occurrence : checked r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, "function"); var pot = { orange:true }; assert.sameValue(typeof pot.propertyIsEnumerable,"function"); assert(!!pot.propertyIsEnumerable("orange")); var word = ""; for(var k in pot) { word += k; } assert.sameValue(word.indexOf("an"), 3);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeInstance.Wrong.unseen_name
#print axioms JsProof.Test262.PrototypeInstance.Wrong.inherited
#print axioms JsProof.Test262.PrototypeInstance.Wrong.wrong_occurrence

end JsProof.Test262.PrototypeInstance.Wrong
