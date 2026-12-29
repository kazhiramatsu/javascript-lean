import Test262DescriptorSymbol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorSymbol.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorSymbol.lexAll s | none
  let c ← DescriptorSymbol.parse ts
  return DescriptorSymbol.check .both c

theorem wrong_symbol : checked r#"var id=Symbol();var another=Symbol();var bag={};Object.defineProperty(bag,id,{value:8,configurable:true});assert.sameValue(another in bag,true);assert.sameValue(id in bag,true);verifyProperty(bag,id,{configurable:true});assert.sameValue(id in bag,false);assert.sameValue(delete bag[id],true);"# = some false := by kernel_rfl
theorem wrong_enumerability : checked r#"var k=Symbol('m');var o={};Object.defineProperty(o,k,{value:4,writable:true});assert.sameValue(k in o,true);verifyProperty(o,k,{writable:true,configurable:false});assert.sameValue(Object.prototype.propertyIsEnumerable.call(o,k),true);o[k]=9;assert.sameValue(o[k],9);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSymbol.Wrong.wrong_symbol
#print axioms JsProof.Test262.DescriptorSymbol.Wrong.wrong_enumerability

end JsProof.Test262.DescriptorSymbol.Wrong
