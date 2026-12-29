import Test262PrototypeInstance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeInstance.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := PrototypeInstance.lexAll s | none
  let c ← PrototypeInstance.parse ts
  return PrototypeInstance.check c

theorem base_constructor : checked r#"var Maker = function() { this.alpha = 7; }; var instance = new Maker; assert.sameValue(typeof Object.prototype.hasOwnProperty, 'function'); assert.sameValue(typeof instance.hasOwnProperty, 'function'); assert(!instance.hasOwnProperty("yellow")); assert(!!instance.hasOwnProperty("alpha"));"# = some true := by kernel_rfl
theorem changed_prototype : checked r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, 'function'); var base = { wing:'red' }; function Bird(name){ this.tail = name } Bird.prototype = base; var hawk = new Bird("short"); assert.sameValue(typeof hawk.propertyIsEnumerable, 'function'); assert(!!hawk.propertyIsEnumerable("tail")); assert(!hawk.propertyIsEnumerable("wing"));"# = some true := by kernel_rfl
theorem literal_index : checked r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, "function"); var pot = { orange:true }; assert.sameValue(typeof pot.propertyIsEnumerable,"function"); assert(!!pot.propertyIsEnumerable("orange")); var word = ""; for(var k in pot) { word += k; } assert.sameValue(word.indexOf("an"), 2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeInstance.Ordinary.base_constructor
#print axioms JsProof.Test262.PrototypeInstance.Ordinary.changed_prototype
#print axioms JsProof.Test262.PrototypeInstance.Ordinary.literal_index

end JsProof.Test262.PrototypeInstance.Ordinary
