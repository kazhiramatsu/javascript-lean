import Test262PrototypeInstance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeInstance.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := PrototypeInstance.lexAll s | return false
  return (PrototypeInstance.parse ts).isSome

theorem excluded_reserved_setter : admitted r#"var Maker = function() { this.__proto__ = 7; }; var instance = new Maker; assert.sameValue(typeof Object.prototype.hasOwnProperty, 'function'); assert.sameValue(typeof instance.hasOwnProperty, 'function'); assert(!instance.hasOwnProperty("yellow")); assert(!!instance.hasOwnProperty("alpha"));"# = false := by kernel_rfl
theorem excluded_wrong_reference : admitted r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, 'function'); var base = { wing:'red' }; function Bird(name){ this.tail = wing } Bird.prototype = base; var hawk = new Bird("short"); assert.sameValue(typeof hawk.propertyIsEnumerable, 'function'); assert(!!hawk.propertyIsEnumerable("tail")); assert(!hawk.propertyIsEnumerable("wing"));"# = false := by kernel_rfl
theorem excluded_duplicate_var : admitted r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, 'function'); var base = { wing:'red' }; function Bird(name){ this.tail = name } Bird.prototype = base; var base = new Bird("short"); assert.sameValue(typeof base.propertyIsEnumerable, 'function'); assert(!!base.propertyIsEnumerable("tail")); assert(!base.propertyIsEnumerable("wing"));"# = false := by kernel_rfl
theorem excluded_same_binding : admitted r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, "function"); var pot = { orange:true }; assert.sameValue(typeof pot.propertyIsEnumerable,"function"); assert(!!pot.propertyIsEnumerable("orange")); var pot = ""; for(var k in pot) { pot += k; } assert.sameValue(pot.indexOf("an"), 2);"# = false := by kernel_rfl
theorem excluded_extra_effect : admitted r#"var Maker = function() { this.alpha = 7; }; var instance = new Maker; assert.sameValue(typeof Object.prototype.hasOwnProperty, 'function'); assert.sameValue(typeof instance.hasOwnProperty, 'function'); assert(!instance.hasOwnProperty("yellow")); assert(!!instance.hasOwnProperty("alpha"));instance.alpha = 2;"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"assert.sameValue(typeof Object.prototype.propertyIsEnumerable, "function"); var pot = { get orange(){ return true; } }; assert.sameValue(typeof pot.propertyIsEnumerable,"function"); assert(!!pot.propertyIsEnumerable("orange")); var word = ""; for(var k in pot) { word += k; } assert.sameValue(word.indexOf("an"), 2);"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeInstance.Boundary.excluded_reserved_setter
#print axioms JsProof.Test262.PrototypeInstance.Boundary.excluded_wrong_reference
#print axioms JsProof.Test262.PrototypeInstance.Boundary.excluded_duplicate_var
#print axioms JsProof.Test262.PrototypeInstance.Boundary.excluded_same_binding
#print axioms JsProof.Test262.PrototypeInstance.Boundary.excluded_extra_effect
#print axioms JsProof.Test262.PrototypeInstance.Boundary.excluded_getter

end JsProof.Test262.PrototypeInstance.Boundary
